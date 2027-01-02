#!/usr/bin/env python3
"""Test the package from the outside, through its command line, replay checker and a consumer project.

    python3 tests/test_package.py              run everything
    python3 tests/test_package.py Cli          run one group (Layout, Examples, Cli, Replay, Consumer)
    python3 tests/test_package.py Cli.test_formats

Needs Leap on the path, or LEAP set to its location. Checks of the calculus
itself are in BrouwserTests and run with `leap build --wfail`.

finite_input_statement and parts of Cli come from lean2zfc 3ec69b8,
tests/test_validator.py. See docs/UPSTREAM.md.
"""

import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "tests" / "fixtures"
LEAP = os.environ.get("LEAP", "leap")
sys.path.insert(0, str(ROOT / "scripts"))
import replay as standalone_replay  # noqa: E402
import upstream  # noqa: E402

PLAIN = ("izf",)
BROUWER = ("izf", "with", "brouwer")
EXAMPLES = {"singleton": PLAIN, "irreflexive": PLAIN, "collectSingletons": PLAIN,
            "outside": PLAIN, "finiteInput": BROUWER}


def run(command, cwd=ROOT):
    r = subprocess.run([str(c) for c in command], cwd=cwd, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def brouwser(*args):
    return run([ROOT / "scripts" / "brouwser", *args])


def replay_cli(*args):
    return run([sys.executable, ROOT / "scripts" / "replay.py", *args])


def finite_input_statement():
    """Spell out the intended theorem using names, independently of Lean's indices."""
    def binary(op):
        return lambda p, q: (op, p, q)

    mem, eq, both, either, imp, each, some = map(
        binary, ("mem", "eq", "conj", "disj", "imp", "all", "ex"))

    def encode(term, scope=()):
        if term == "bot":
            return term
        op, p, q = term
        if op in ("all", "ex"):
            return {op: {"body": encode(q, (p,) + scope)}}
        if op in ("mem", "eq"):
            return {op: {"i": scope.index(p), "j": scope.index(q)}}
        return {op: {"p": encode(p, scope), "q": encode(q, scope)}}

    def iff(p, q):
        return both(imp(p, q), imp(q, p))

    def inductive(w):
        empty = each("x", imp(mem("x", "zero"), "bot"))
        base = some("zero", both(mem("zero", w), empty))
        succ = each("z", iff(mem("z", "s"), either(mem("z", "x"), eq("z", "x"))))
        return both(base, each("x", imp(mem("x", w), some("s", both(mem("s", w), succ)))))

    def pair(x, y):
        singleton = each("u", iff(mem("u", "z"), eq("u", x)))
        double = each("u", iff(mem("u", "z"), either(eq("u", x), eq("u", y))))
        return each("z", iff(mem("z", "p"), either(singleton, double)))

    def value(f, x, y):
        return some("p", both(mem("p", f), pair(x, y)))

    def number(x, body):
        return some(x, both(mem(x, "w"), body))

    def sequences(a, body):
        pairs = each("p", imp(mem("p", a), number("x", number("y", pair("x", "y")))))
        unique = each("t", imp(value(a, "x", "t"), eq("t", "y")))
        total = each("x", imp(mem("x", "w"), number("y", both(value(a, "x", "y"), unique))))
        return each(a, imp(both(pairs, total), body))

    def unique_at(a):
        return each("m", imp(value("F", a, "m"), eq("m", "n")))

    subset = each("i", imp(mem("i", "w"), mem("i", "S")))
    omega = both(inductive("w"), each("S", imp(inductive("S"), subset)))
    total = sequences("a", number("n", value("F", "a", "n")))
    unique = sequences("a", each("n", imp(value("F", "a", "n"), unique_at("a"))))
    same = each("y", iff(value("a", "i", "y"), value("b", "i", "y")))
    agree = each("i", imp(mem("i", "k"), same))
    output = both(value("F", "b", "n"), unique_at("b"))
    local = sequences("a", number("k", number("n", sequences("b", imp(agree, output)))))
    return encode(each("F", each("w", imp(omega, imp(total, imp(unique, local))))))


class Case(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = pathlib.Path(folder.name).resolve()

    def accepted(self, result, text=""):
        code, out = result
        self.assertEqual(code, 0, out)
        self.assertIn(text, out)
        return out

    def rejected(self, result, reason):
        code, out = result
        self.assertNotEqual(code, 0, out)
        self.assertIn(reason, out)


class Layout(Case):
    def test_core_is_self_contained(self):
        """No JSON, files, commands or Mathlib below `import Brouwser`."""
        core = {p[:-len(".lean")].replace("/", ".") for p in upstream.CORE.values()}
        for path in ["Brouwser.lean", *upstream.CORE.values()]:
            imports = re.findall(r"^\s*(?:public |meta )*import (.+)$", (ROOT / path).read_text(), re.M)
            self.assertLessEqual(set(imports), core, path)


class Examples(Case):
    def test_source_needs_no_package(self):
        source = ROOT / "examples" / "Transfer.lean"
        self.assertNotIn("import", re.sub(r"/-.*?-/", "", source.read_text(), flags=re.S))
        self.accepted(run([LEAP, "lean", source]))

    def test_companion(self):
        out = self.accepted(run([LEAP, "lean", ROOT / "examples" / "TransferIZF.lean"]))
        self.assertIn("transfer (supplied proof)", out)
        self.assertIn("transfer (direct translation)", out)
        self.assertEqual(out.count("transfer accepted logic=intuitionistic theory=izf"), 2)
        self.assertIn("α ↦ D, P ↦ A, Q ↦ B", out)
        self.assertIn("x0 ∈ D ∧ x0 ∈ B", out)

    def test_export_and_replay(self):
        """Compare a translation with the independently written goal and proof."""
        companion = (ROOT / "examples" / "TransferIZF.lean").read_text()
        cert, stmt = self.dir / "auto.json", self.dir / "auto.stmt.json"
        manual, goal = self.dir / "hand.json", self.dir / "hand.stmt.json"
        name = "Brouwser.Examples.transfer"
        driver = self.dir / "Export.lean"
        driver.write_text(companion + f"""
#izf_statement {name}
#certify Brouwser.Examples.transferCertificate using izf to "{manual}" "{goal}"
#certify_theorem {name} using izf to "{cert}" "{stmt}"
""")
        out = self.accepted(run([LEAP, "lean", driver]))
        self.assertEqual(stmt.read_bytes(), goal.read_bytes())
        self.assertEqual(cert.read_bytes(), manual.read_bytes())
        self.assertIn(goal.read_text().strip(), out)
        lean_out = self.accepted(brouwser("izf", "check", cert, goal), "ACCEPTED")
        py_out = self.accepted(replay_cli("izf", cert, goal), "ACCEPTED")
        self.assertEqual(py_out, lean_out)

    def test_complement_example(self):
        """Translate and independently replay the relative-complement example using Separation."""
        source = ROOT / "examples" / "Complement.lean"
        self.assertNotIn("import", re.sub(r"/-.*?-/", "", source.read_text(), flags=re.S))
        self.accepted(run([LEAP, "lean", source]))
        companion_path = ROOT / "examples" / "ComplementIZF.lean"
        out = self.accepted(run([LEAP, "lean", companion_path]))
        self.assertIn("complement (supplied proof)", out)
        self.assertIn("complement (direct translation)", out)
        self.assertEqual(out.count("Separation for z ∈ param0 → ⊥ [#0 ∈ #2 → ⊥]"), 2)

        companion = companion_path.read_text()
        cert, stmt = self.dir / "comp_auto.json", self.dir / "comp_auto.stmt.json"
        manual, goal = self.dir / "comp_hand.json", self.dir / "comp_hand.stmt.json"
        driver = self.dir / "ExportComplement.lean"
        driver.write_text(companion + f"""
#certify Brouwser.Examples.complementCertificate using izf to "{manual}" "{goal}"
#certify_theorem Brouwser.Examples.complement using izf to "{cert}" "{stmt}"
""")
        self.accepted(run([LEAP, "lean", driver]))
        self.assertEqual(stmt.read_bytes(), goal.read_bytes())
        for c_path in (cert, manual):
            lean_out = self.accepted(brouwser("izf", "check", c_path, goal), "Separation for z ∈ param0 → ⊥ [#0 ∈ #2 → ⊥]")
            py_out = self.accepted(replay_cli("izf", c_path, goal), "Separation for z ∈ param0 → ⊥ [#0 ∈ #2 → ⊥]")
            self.assertEqual(py_out, lean_out)
            doc = json.loads(c_path.read_text())
            doc_logic = dict(doc, theory="none")
            expected = standalone_replay.decode_formula(json.loads(goal.read_text()))
            with self.assertRaisesRegex(standalone_replay.ReplayError, "set axiom in pure logic"):
                standalone_replay.check_document(standalone_replay.Theory.LOGIC, expected, doc_logic)

        # Dropping the subset carrier bound must fail statement comparison.
        unbounded = self.dir / "UnboundedComplement.lean"
        unbounded.write_text(companion.replace(".ex (.conj subsetD complementProp)", ".ex complementProp"))
        self.rejected(run([LEAP, "lean", unbounded]), "certificate statement differs from source")

        # Changing ¬ P x to P x must fail statement comparison against complementCertificate.
        altered = self.dir / "AlteredComplement.lean"
        altered.write_text(companion + """
theorem identitySubset {α : Type} (P : α → Prop) : ∃ Q : α → Prop, ∀ x, Q x ↔ P x :=
  ⟨P, fun _ => Iff.rfl⟩
#certify_theorem identitySubset using izf from Brouwser.Examples.complementCertificate
""")
        self.rejected(run([LEAP, "lean", altered]), "certificate statement differs from source")

    def test_set_examples(self):
        """Check automatic exports, individual axiom policies and damaged witnesses."""
        cases = {
            "singleton": ("direct translation", ["pairing"]),
            "image": ("direct translation", ["collection", "separation"]),
            "emptyElim": ("constructed proof", ["empty"]),
            "unitUnique": ("constructed proof", ["empty", "pairing"]),
            "graphTotal": ("direct translation", []),
            "graphUnique": ("direct translation", []),
            "graphTransport": ("direct translation", []),
            "graphPreimage": ("direct translation", []),
        }
        commands = []
        for module in ("Singleton", "Image", "EmptyUnit", "Graphs"):
            source = ROOT / "examples" / f"{module}.lean"
            self.assertNotIn("import", re.sub(r"/-.*?-/", "", source.read_text(), flags=re.S))
            self.accepted(run([LEAP, "lean", source]))
            commands.append(f"import BrouwserTests.{module}")
            self.accepted(run([LEAP, "lean", ROOT / "examples" / f"{module}IZF.lean"]))
        commands.append("import Brouwser.IZF.Translate")
        for name in cases:
            commands.append(f'#certify_theorem Brouwser.Examples.{name} using izf to '
                            f'"{self.dir}/{name}.json" "{self.dir}/{name}.stmt.json"')
        driver = self.dir / "SetExamples.lean"
        driver.write_text("\n".join(commands) + "\n")
        out = self.accepted(run([LEAP, "lean", driver]))
        for name, (method, kinds) in cases.items():
            with self.subTest(name=name):
                self.assertIn(f"Brouwser.Examples.{name} ({method})", out)
                cert = self.dir / f"{name}.json"
                stmt = self.dir / f"{name}.stmt.json"
                self.assertEqual(self.accepted(brouwser("izf", "check", cert, stmt)),
                                 self.accepted(replay_cli("izf", cert, stmt)))
                doc = json.loads(cert.read_text())
                goal = standalone_replay.decode_formula(json.loads(stmt.read_text()))
                proof = standalone_replay.check_document(standalone_replay.Theory.IZF, goal, doc)
                self.assertEqual([a.kind for a in standalone_replay.distinct_axioms(proof)], kinds)
                logic = standalone_replay.Theory.LOGIC
                if kinds:
                    with self.assertRaisesRegex(standalone_replay.ReplayError, "set axiom in pure logic"):
                        standalone_replay.check_document(logic, goal, dict(doc, theory="none"))
                    self.assertTrue(self.replace_axiom(doc["proof"], kinds[-1]))
                else:
                    standalone_replay.check_document(logic, goal, dict(doc, theory="none"))
                    # Lose the graph restriction while retaining the original statement.
                    doc["proof"]["allI"]["body"]["allI"]["body"]["impI"]["premise"] = "bot"
                cert.write_text(json.dumps(doc))
                self.rejected(brouwser("izf", "check", cert, stmt), "REJECTED:")
                self.rejected(replay_cli("izf", cert, stmt), "REJECTED:")

    def replace_axiom(self, node, kind):
        """Substitute Union at one specific set axiom leaf."""
        if not isinstance(node, dict):
            return False
        if "ax" in node:
            ax = node["ax"]["a"]
            if ax == kind or (isinstance(ax, dict) and kind in ax):
                node["ax"]["a"] = "union"
                return True
        return any(self.replace_axiom(child, kind) for child in node.values())

    def test_changed_conclusion(self):
        """A valid proof of a different theorem cannot reuse the old certificate."""
        companion = (ROOT / "examples" / "TransferIZF.lean").read_text()
        changed = self.dir / "Changed.lean"
        cert, stmt = self.dir / "cert.json", self.dir / "stmt.json"
        changed.write_text(companion + f"""
theorem changed {{α : Type}} (P Q : α → Prop) (_ : ∀ x, P x → Q x)
    (h : ∃ x, P x) : ∃ x, P x := h
#certify_theorem changed using izf
#certify_theorem changed using izf from Brouwser.Examples.transferCertificate to "{cert}" "{stmt}"
""")
        code, out = run([LEAP, "lean", changed])
        self.assertIn("changed accepted logic=intuitionistic", out)
        self.rejected((code, out), "changed: certificate statement differs from source")
        self.assertFalse(cert.exists() or stmt.exists())

    def test_domain_bound(self):
        companion = (ROOT / "examples" / "TransferIZF.lean").read_text()
        bad = self.dir / "Unbounded.lean"
        bad.write_text(companion.replace(".ex (.conj (.mem 0 3) (.mem 0 1))", ".ex (.mem 0 1)"))
        self.rejected(run([LEAP, "lean", bad]), "certificate statement differs from source")

    def test_unsupported(self):
        driver = self.dir / "Unsupported.lean"
        driver.write_text("""import Brouwser.IZF.Translate
theorem unsupported {α : Type} (_P : α → Prop) (_x : α) : True := True.intro
#izf_statement unsupported
theorem classicalChoice {α : Type} (P : α → Prop) (x : α) : P x ∨ ¬ P x := Classical.em _
#izf_statement classicalChoice
#certify_theorem classicalChoice using izf
theorem viaLemma {α : Type} (P : α → Prop) (x : α) (h : P x) : P x := id h
#izf_statement viaLemma
#certify_theorem viaLemma using izf
axiom postulated {α : Type} (P : α → Prop) (x : α) : P x
theorem usesAxiom {α : Type} (P : α → Prop) (x : α) : P x := postulated P x
#certify_theorem usesAxiom using izf
theorem viaClassical {α : Type} (P : α → Prop) (x : α) (h : P x) : P x :=
  Classical.byContradiction fun hn => hn h
#certify_theorem viaClassical using izf
axiom fakeUnit : ∃ a : Unit, ∀ b : Unit, b = a
theorem viaFakeUnit : ∃ a : Unit, ∀ b : Unit, b = a := fakeUnit
#certify_theorem viaFakeUnit using izf
theorem nestedApp {α : Type} (f : α → α) (x y : α) (h : f (f x) = y) : f (f x) = y := h
#izf_statement nestedApp
""")
        code, out = run([LEAP, "lean", driver])
        self.rejected((code, out), "statement translation: unsupported dependency True")
        self.assertIn("unsupported (line 2,", out)
        self.assertRegex(out, r"classicalChoice .*proof depends on axiom")
        self.assertIn("proof translation: unsupported dependency id", out)
        self.assertIn("proof depends on axiom postulated", out)
        self.assertRegex(out, r"viaClassical .*proof depends on axiom")
        self.assertIn("proof depends on axiom fakeUnit", out)
        self.assertRegex(out, r"nestedApp .*statement translation: unsupported")
        self.assertNotIn("accepted logic=", out)

    def test_wrong_witness_property(self):
        text = (ROOT / "examples" / "TransferIZF.lean").read_text()
        self.assertEqual(text.count(".andI inD inB"), 1)
        bad = self.dir / "Bad.lean"
        bad.write_text(text.replace(".andI inD inB", ".andI inD inA"))
        self.rejected(run([LEAP, "lean", bad]), "witness does not establish existential body")


class Cli(Case):
    def test_distinct_outputs(self):
        path = self.dir / "out.json"
        alias = f"{self.dir}/./out.json"
        self.rejected(brouwser("izf", "emit", "outside", path, alias), "expected two distinct paths")
        self.assertFalse(path.exists())
        # Exercise exclusive creation and rollback on a case-insensitive volume.
        probe = self.dir / "CASE"
        probe.touch()
        if (self.dir / "case").exists():
            self.rejected(brouwser("izf", "emit", "outside", path, self.dir / "OUT.json"),
                          "expected two distinct paths")
            self.assertFalse(path.exists())
        path.write_text("original")
        link = self.dir / "alias.json"
        link.symlink_to(path)
        self.rejected(brouwser("izf", "emit", "outside", path, link), "expected two distinct paths")
        self.assertEqual(path.read_text(), "original")
        hard = self.dir / "hard.json"
        os.link(path, hard)
        self.rejected(brouwser("izf", "emit", "outside", path, hard), "expected two distinct paths")
        self.assertEqual(path.read_text(), "original")
        missing = self.dir / "missing.json"
        dangling = self.dir / "dangling.json"
        dangling.symlink_to(missing)
        self.rejected(
            brouwser("izf", "emit", "outside", dangling, missing),
            "refusing to write through dangling symlink",
        )
        self.assertFalse(missing.exists())
        self.rejected(brouwser("izf", "emit", "outside", path, missing / "goal.json"),
                      "expected an output directory")
        self.assertEqual(path.read_text(), "original")
        self.rejected(
            brouwser("izf", "emit", "outside", self.dir, self.dir / "stmt.json"),
            "expected an output file",
        )

    def test_formats(self):
        """Files written by lean2zfc replay here, and both tools write the same bytes."""
        for name, mode in EXAMPLES.items():
            with self.subTest(name):
                theirs = FIXTURES / f"{name}.json", FIXTURES / f"{name}.stmt.json"
                ours = self.dir / f"{name}.json", self.dir / f"{name}.stmt.json"
                self.accepted(brouwser(*mode, "check", *theirs), "ACCEPTED")
                self.accepted(brouwser(*mode, "emit", name, *ours), f"{name} accepted")
                for a, b in zip(theirs, ours):
                    self.assertEqual(a.read_bytes(), b.read_bytes())

    def test_plain(self):
        cert, stmt = FIXTURES / "outside.json", FIXTURES / "outside.stmt.json"
        # Independently spell out ∀ A, ∃ B, B ∉ A.
        body = {"imp": {"p": {"mem": {"i": 0, "j": 1}}, "q": "bot"}}
        self.assertEqual(json.loads(stmt.read_text()), {"all": {"body": {"ex": {"body": body}}}})
        doc = json.loads(cert.read_text())
        bad = self.dir / "bad.json"
        bad.write_text(json.dumps("bot"))
        self.rejected(brouwser("izf", "check", cert, bad), "REJECTED: certificate statement differs")
        bad.write_text(json.dumps(dict(doc, logic="classical")))
        self.rejected(brouwser("izf", "check", bad, stmt),
                      "REJECTED: malformed certificate or wrong theory")
        bad.write_text(json.dumps(dict(doc, proof={"hyp": {"index": 0}})))
        self.rejected(brouwser("izf", "check", bad, stmt), "REJECTED: unbound hypothesis")
        self.rejected(brouwser("check", cert, stmt), "usage: brouwser izf")

    def test_brouwer(self):
        cert, stmt = FIXTURES / "finiteInput.json", FIXTURES / "finiteInput.stmt.json"
        self.assertEqual(json.loads(stmt.read_text()), finite_input_statement())
        # Plain IZF must reject the proof before writing either output.
        outputs = self.dir / "c.json", self.dir / "s.json"
        self.rejected(brouwser("izf", "emit", "finiteInput", *outputs),
                      "weak continuity requires izf with brouwer")
        self.assertFalse(any(p.exists() for p in outputs))
        out = self.accepted(brouwser(*BROUWER, "check", cert, stmt), "theory=izf+brouwer")
        permitted, used = out.split("axiom instances used:")
        self.assertIn("Set Induction, WC-N", permitted)
        self.assertRegex(used, r"\A\n  WC-N for [^\n]+\n*\Z")
        # The header and the proof are checked independently.
        doc = json.loads(cert.read_text())
        edited = self.dir / "edited.json"
        for label, reason in [("izf+brouwer", "malformed certificate or wrong theory"),
                              ("izf", "weak continuity requires izf with brouwer")]:
            edited.write_text(json.dumps(dict(doc, theory=label)))
            self.rejected(brouwser("izf", "check", edited, stmt), "REJECTED: " + reason)


class Replay(Case):
    """Independent Python 3 replay checker: cross-checks and untrusted-input hardening."""

    def test_no_toolchain_dependency(self):
        source = (ROOT / "scripts" / "replay.py").read_text()
        self.assertNotIn("subprocess", source)
        self.assertNotIn("leap", source.lower().split('"""', 2)[2])

    def test_fixtures_match_reference(self):
        for name, mode in EXAMPLES.items():
            with self.subTest(name):
                cert, stmt = FIXTURES / f"{name}.json", FIXTURES / f"{name}.stmt.json"
                lean_out = self.accepted(brouwser(*mode, "check", cert, stmt), "ACCEPTED")
                py_out = self.accepted(replay_cli(*mode, cert, stmt), "ACCEPTED")
                self.assertEqual(py_out, lean_out)

    def test_damaged_proofs_cross_checked(self):
        """Valid-JSON tampering and broken derivations must fail in both checkers."""
        outside_doc = json.loads((FIXTURES / "outside.json").read_text())
        outside_stmt = FIXTURES / "outside.stmt.json"
        wc_doc = json.loads((FIXTURES / "finiteInput.json").read_text())
        wc_stmt = FIXTURES / "finiteInput.stmt.json"

        def both_reject(mode, doc_obj, stmt_path, reason):
            cert = self.dir / "bad_cert.json"
            cert.write_text(json.dumps(doc_obj))
            self.rejected(replay_cli(*mode, cert, stmt_path), "REJECTED: " + reason)
            self.rejected(brouwser(*mode, "check", cert, stmt_path), "REJECTED: " + reason)

        # Altered header, extra fields, statement mismatch, relabeled WC-N.
        both_reject(PLAIN, dict(outside_doc, logic="classical"), outside_stmt,
                    "malformed certificate or wrong theory")
        both_reject(PLAIN, dict(outside_doc, format="lean2zfc.izf.v0"), outside_stmt,
                    "malformed certificate or wrong theory")
        both_reject(PLAIN, dict(outside_doc, extra=None), outside_stmt,
                    "malformed certificate or wrong theory")
        both_reject(PLAIN, dict(outside_doc, statement="bot"), outside_stmt,
                    "certificate statement differs from expected statement")
        both_reject(PLAIN, dict(outside_doc, proof={"hyp": {"index": 0}}), outside_stmt,
                    "unbound hypothesis")
        both_reject(PLAIN, wc_doc, wc_stmt, "malformed certificate or wrong theory")
        both_reject(PLAIN, dict(wc_doc, theory="izf"), wc_stmt,
                    "weak continuity requires izf with brouwer")
        both_reject(BROUWER, outside_doc, outside_stmt, "malformed certificate or wrong theory")

        # Broken derivations: escaping fresh variable, bad witness, Russell separation capture.
        bad_stmt = self.dir / "custom.stmt.json"
        mem01 = {"mem": {"i": 0, "j": 1}}
        rhs = {"conj": {"p": {"mem": {"i": 0, "j": 2}}, "q": {"imp": {"p": mem01, "q": "bot"}}}}
        russell_stmt = {"all": {"body": {"ex": {"body": {"all": {"body": {
            "conj": {"p": {"imp": {"p": mem01, "q": rhs}}, "q": {"imp": {"p": rhs, "q": mem01}}}
        }}}}}}}
        bad_stmt.write_text(json.dumps(russell_stmt))
        russell_doc = {
            "format": "lean2zfc.izf.v1",
            "logic": "intuitionistic",
            "theory": "izf",
            "statement": russell_stmt,
            "proof": {"ax": {"a": {"separation": {"predicate": {"imp": {"p": mem01, "q": "bot"}}}}}},
        }
        both_reject(PLAIN, russell_doc, bad_stmt, "proof conclusion differs from expected statement")

        bot_stmt = self.dir / "bot.stmt.json"
        bot_stmt.write_text(json.dumps("bot"))
        for proof, reason in [
            ({"allI": {"body": {"fresh": {"goal": {"eq": {"i": 0, "j": 0}}, "d": {"eqRefl": {"i": 0}}}}}},
             "fresh parameter must not escape"),
            ({"allI": {"body": {"exI": {"body": {"mem": {"i": 0, "j": 1}}, "witness": 0, "d": {"eqRefl": {"i": 0}}}}}},
             "witness does not establish existential body"),
            ({"impI": {"premise": {"disj": {"p": "bot", "q": {"ex": {"body": {"eq": {"i": 0, "j": 0}}}}}},
                       "body": {"orE": {"d": {"hyp": {"index": 0}}, "l": {"hyp": {"index": 0}}, "r": {"hyp": {"index": 0}}}}}},
             "case conclusions differ"),
        ]:
            doc = {"format": "lean2zfc.izf.v1", "logic": "intuitionistic", "theory": "izf",
                   "statement": "bot", "proof": proof}
            both_reject(PLAIN, doc, bot_stmt, reason)

    def test_untrusted_inputs(self):
        cert = FIXTURES / "outside.json"
        stmt = FIXTURES / "outside.stmt.json"
        bad = self.dir / "untrusted.json"

        # Malformed JSON, trailing garbage, non-UTF-8, BOM, non-standard constants.
        for payload, reason in [
            (b"{", "malformed JSON"),
            (b'{"a":1} trailing', "malformed JSON"),
            (b"\xff\xfe", "not valid UTF-8"),
            (b"\xef\xbb\xbf" + cert.read_bytes(), "malformed JSON"),
            (b'{"format": NaN}', "non-standard JSON constant"),
            (b'{"format": Infinity}', "non-standard JSON constant"),
        ]:
            bad.write_bytes(payload)
            self.rejected(replay_cli("izf", bad, stmt), reason)

        # Duplicate JSON keys at top level and inside nested objects.
        raw_outside = cert.read_text().strip()
        dup_top = raw_outside[:-1] + ',"theory":"izf"}'
        bad.write_text(dup_top)
        self.rejected(replay_cli("izf", bad, stmt), "duplicate JSON field: theory")
        dup_nested = raw_outside.replace('{"i":0,"j":1}', '{"i":0,"i":0,"j":1}', 1)
        bad.write_text(dup_nested)
        self.rejected(replay_cli("izf", bad, stmt), "duplicate JSON field: i")

        # Scalar type confusion (bools, floats, negative ints, oversized digit strings).
        for bad_idx in [True, False, -1, 0.0, "0"]:
            doc = json.loads(raw_outside)
            doc["proof"] = {"hyp": {"index": bad_idx}}
            bad.write_text(json.dumps(doc))
            self.rejected(replay_cli("izf", bad, stmt), "expected non-negative integer")
        bad.write_text('{"hyp":{"index":' + "9" * 5000 + "}}")
        self.rejected(replay_cli("izf", bad, stmt), "malformed JSON")

        # Extra field nested inside an axiom node.
        doc = json.loads(raw_outside)
        doc["proof"] = {"ax": {"a": "empty", "extra": None}}
        bad.write_text(json.dumps(doc))
        self.rejected(replay_cli("izf", bad, stmt), "malformed ax proof")

        # Nesting depth limit (both pathological deep input and tighter --max-depth).
        deep = '{"a":' * 600 + "0" + "}" * 600
        bad.write_text(deep)
        self.rejected(replay_cli("izf", bad, stmt), "JSON nesting exceeds limit")
        self.rejected(replay_cli("--max-depth", "10", "izf", cert, stmt), "JSON nesting exceeds limit")
        self.rejected(replay_cli("--max-depth", "9999", "izf", cert, stmt), "nesting limit must be between")

        # Size limit and non-regular file (directory).
        self.rejected(replay_cli("--max-bytes", "100", "izf", cert, stmt), "input exceeds size limit")
        self.rejected(replay_cli("izf", self.dir, stmt), "expected a regular file")
        self.rejected(replay_cli("check", cert, stmt), "usage: replay.py")

    def test_all_rules_and_fixed_axioms(self):
        """Exercise rules and fixed axioms not covered by the five upstream fixtures."""
        R = standalone_replay
        # Fixed axioms under IZF and rejected under pure logic.
        for name in ("extensionality", "empty", "pairing", "union", "powerset", "infinity"):
            ax = R.Axiom(name)
            R.check(R.Theory.IZF, ax.formula(), R.Ax(ax))
            with self.assertRaisesRegex(R.ReplayError, "set axiom in pure logic"):
                R.check(R.Theory.LOGIC, ax.formula(), R.Ax(ax))
        # Fresh, eqRefl, eqSubst, absurd, orR in pure logic.
        p = R.Ex(R.Eq(0, 0))
        R.check(R.Theory.LOGIC, p, R.Fresh(p, R.ExI(R.Eq(0, 0), 0, R.EqRefl(0))))
        R.check(R.Theory.LOGIC, R.Imp(R.BOT, p), R.ImpI(R.BOT, R.Absurd(p, R.Hyp(0))))
        R.check(R.Theory.LOGIC, R.Imp(p, R.Disj(R.BOT, p)), R.ImpI(p, R.OrR(R.BOT, R.Hyp(0))))
        body = R.All(R.Mem(0, 1))
        subst = R.EqSubst(body, R.Hyp(1), R.Hyp(0))
        R.check(
            R.Theory.LOGIC,
            R.All(R.All(R.Imp(R.Eq(1, 0), R.Imp(R.All(R.Mem(0, 2)), R.All(R.Mem(0, 1)))))),
            R.AllI(R.AllI(R.ImpI(R.Eq(1, 0), R.ImpI(R.All(R.Mem(0, 2)), subst)))),
        )


class Consumer(Case):
    def test_fresh_project(self):
        """Certify from a separate project without touching its theorem or its pin."""
        skip = shutil.ignore_patterns(".git", ".lake", "__pycache__")
        shutil.copytree(ROOT, self.dir / "brouwser", ignore=skip)
        project = self.dir / "consumer"
        shutil.copytree(ROOT / "tests" / "consumer", project, ignore=skip)
        shutil.copy(ROOT / "examples" / "Transfer.lean", project)
        kept = {p: p.read_bytes() for p in project.iterdir() if p.is_file()}
        # The theorem builds first on its own, then the companion is added.
        self.accepted(run([LEAP, "build", "--wfail", "+Transfer"], project))
        out = self.accepted(run([LEAP, "build", "--wfail"], project))
        self.assertIn("Brouwser.Examples.transfer (direct translation)", out)
        self.assertIn("plain accepted logic=intuitionistic theory=izf\n", out)
        self.assertIn("continuity accepted logic=intuitionistic theory=izf+brouwer\n", out)
        for path, before in kept.items():
            self.assertEqual(path.read_bytes(), before, path.name)


if __name__ == "__main__":
    unittest.main()
