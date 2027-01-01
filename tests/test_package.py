#!/usr/bin/env python3
"""Test the package from the outside, through its command line and a consumer project.

    python3 tests/test_package.py              run everything
    python3 tests/test_package.py Cli          run one group (Layout, Examples, Cli, Consumer)
    python3 tests/test_package.py Cli.test_formats

Needs Leap on the path, or LEAP set to its location. Checks of the calculus
itself are in BrouwserTests and run with `leap build --wfail`.

finite_input_statement and parts of Cli come from lean2zfc e464305,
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
        self.accepted(brouwser("izf", "check", cert, goal), "ACCEPTED")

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
theorem unsupported {α : Type} (P : α → Prop) (x : α) : P x ∨ ¬ P x := Classical.em _
#izf_statement unsupported
theorem viaLemma {α : Type} (P : α → Prop) (x : α) (h : P x) : P x := id h
#izf_statement viaLemma
#certify_theorem viaLemma using izf
axiom postulated {α : Type} (P : α → Prop) (x : α) : P x
theorem usesAxiom {α : Type} (P : α → Prop) (x : α) : P x := postulated P x
#certify_theorem usesAxiom using izf
theorem viaClassical {α : Type} (P : α → Prop) (x : α) (h : P x) : P x :=
  Classical.byContradiction fun hn => hn h
#certify_theorem viaClassical using izf
""")
        code, out = run([LEAP, "lean", driver])
        self.rejected((code, out), "statement translation: unsupported dependency Or")
        self.assertIn("unsupported (line 2,", out)
        self.assertIn("proof translation: unsupported dependency id", out)
        self.assertIn("proof depends on axiom postulated", out)
        self.assertRegex(out, r"viaClassical .*proof depends on axiom")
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
        path.write_text("original")
        link = self.dir / "alias.json"
        link.symlink_to(path)
        self.rejected(brouwser("izf", "emit", "outside", path, link), "expected two distinct paths")
        self.assertEqual(path.read_text(), "original")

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
