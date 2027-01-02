#!/usr/bin/env python3
"""Independent verifier for Brouwser / lean2zfc IZF certificates.

Verifies a `lean2zfc.izf.v1` JSON certificate against a separately supplied
statement JSON file under an explicitly selected theory, using only the
Python 3 standard library. Does not invoke Lean, Leap or any generator.

    python3 scripts/replay.py izf CERT STMT
    python3 scripts/replay.py izf with brouwer CERT STMT
"""

from __future__ import annotations

from dataclasses import dataclass
import enum
import json
import os
import pathlib
import stat
import sys
from typing import Any, Callable

FORMAT = "lean2zfc.izf.v1"
LOGIC = "intuitionistic"
DEFAULT_MAX_BYTES = 16 * 1024 * 1024
DEFAULT_MAX_DEPTH = 512
HARD_MAX_DEPTH = 512


class ReplayError(Exception):
    """Raised when an untrusted input or derivation is rejected."""


class Theory(enum.Enum):
    LOGIC = "none"
    IZF = "izf"
    IZF_BROUWER = "izf+brouwer"

    @property
    def tag(self) -> str:
        return self.value

    def allows(self, ax: Axiom) -> bool:
        if self is Theory.LOGIC:
            return False
        if ax.kind == "weakContinuity":
            return self is Theory.IZF_BROUWER
        return True

    def permitted(self) -> list[str]:
        if self is Theory.LOGIC:
            return []
        base = [
            "Extensionality",
            "Empty Set",
            "Pairing",
            "Union",
            "Powerset",
            "Infinity",
            "Separation",
            "Collection",
            "Set Induction",
        ]
        if self is Theory.IZF_BROUWER:
            return base + ["WC-N"]
        return base


# --- Formulas ---


class Formula:
    pass


@dataclass(frozen=True, slots=True)
class Mem(Formula):
    i: int
    j: int


@dataclass(frozen=True, slots=True)
class Eq(Formula):
    i: int
    j: int


@dataclass(frozen=True, slots=True)
class Bot(Formula):
    pass


@dataclass(frozen=True, slots=True)
class Imp(Formula):
    p: Formula
    q: Formula


@dataclass(frozen=True, slots=True)
class Conj(Formula):
    p: Formula
    q: Formula


@dataclass(frozen=True, slots=True)
class Disj(Formula):
    p: Formula
    q: Formula


@dataclass(frozen=True, slots=True)
class All(Formula):
    body: Formula


@dataclass(frozen=True, slots=True)
class Ex(Formula):
    body: Formula


BOT = Bot()


def neg(p: Formula) -> Formula:
    return Imp(p, BOT)


def iff(p: Formula, q: Formula) -> Formula:
    return Conj(Imp(p, q), Imp(q, p))


def lift_ren(f: Callable[[int], int]) -> Callable[[int], int]:
    return lambda n: 0 if n == 0 else f(n - 1) + 1


def wf_at(depth: int, p: Formula) -> bool:
    if isinstance(p, (Mem, Eq)):
        return p.i < depth and p.j < depth
    if isinstance(p, Bot):
        return True
    if isinstance(p, (Imp, Conj, Disj)):
        return wf_at(depth, p.p) and wf_at(depth, p.q)
    if isinstance(p, (All, Ex)):
        return wf_at(depth + 1, p.body)
    raise AssertionError(f"unexpected formula: {p!r}")


def ren(f: Callable[[int], int], p: Formula) -> Formula:
    if isinstance(p, Mem):
        return Mem(f(p.i), f(p.j))
    if isinstance(p, Eq):
        return Eq(f(p.i), f(p.j))
    if isinstance(p, Bot):
        return BOT
    if isinstance(p, Imp):
        return Imp(ren(f, p.p), ren(f, p.q))
    if isinstance(p, Conj):
        return Conj(ren(f, p.p), ren(f, p.q))
    if isinstance(p, Disj):
        return Disj(ren(f, p.p), ren(f, p.q))
    if isinstance(p, All):
        return All(ren(lift_ren(f), p.body))
    if isinstance(p, Ex):
        return Ex(ren(lift_ren(f), p.body))
    raise AssertionError(f"unexpected formula: {p!r}")


def shift(p: Formula) -> Formula:
    return ren(lambda n: n + 1, p)


def inst(body: Formula, i: int) -> Formula:
    return ren(lambda n: i if n == 0 else n - 1, body)


def formula_text(p: Formula, nested: bool = False,
                 args: tuple[str, ...] | None = None, depth: int = 0) -> str:
    def group(s: str) -> str:
        return f"({s})" if nested else s

    def name(i: int) -> str:
        if args is None:
            return f"#{i}"
        if i < depth:
            return f"u{depth - i - 1}"
        i -= depth
        return args[i] if i < len(args) else f"param{i - len(args)}"

    if isinstance(p, (Mem, Eq)):
        op = "∈" if isinstance(p, Mem) else "="
        return f"{name(p.i)} {op} {name(p.j)}"
    if isinstance(p, Bot):
        return "⊥"
    if isinstance(p, (Imp, Conj, Disj)):
        op = {Imp: "→", Conj: "∧", Disj: "∨"}[type(p)]
        left = formula_text(p.p, True, args, depth)
        right = formula_text(p.q, True, args, depth)
        return group(f"{left} {op} {right}")
    if isinstance(p, (All, Ex)):
        op = "∀" if isinstance(p, All) else "∃"
        binder = "" if args is None else f" u{depth},"
        return group(f"{op}{binder} {formula_text(p.body, True, args, depth + 1)}")
    raise AssertionError(f"unexpected formula: {p!r}")


# --- Brouwer WC-N definitions ---


def inductive_set(w: int) -> Formula:
    base = Ex(Conj(Mem(0, w + 1), All(neg(Mem(0, 1)))))
    succ = Ex(Conj(Mem(0, w + 2), All(iff(Mem(0, 1), Disj(Mem(0, 2), Eq(0, 2))))))
    return Conj(base, All(Imp(Mem(0, w + 1), succ)))


def omega(w: int) -> Formula:
    return Conj(
        inductive_set(w),
        All(Imp(inductive_set(0), All(Imp(Mem(0, w + 2), Mem(0, 1))))),
    )


def ordered_pair(p: int, x: int, y: int) -> Formula:
    singleton = All(iff(Mem(0, 1), Eq(0, x + 2)))
    pair = All(iff(Mem(0, 1), Disj(Eq(0, x + 2), Eq(0, y + 2))))
    return All(iff(Mem(0, p + 1), Disj(singleton, pair)))


def value(f: int, x: int, y: int) -> Formula:
    return Ex(Conj(Mem(0, f + 1), ordered_pair(0, x + 1, y + 1)))


def sequence(f: int, w: int) -> Formula:
    pairs = All(
        Imp(
            Mem(0, f + 1),
            Ex(Conj(Mem(0, w + 2), Ex(Conj(Mem(0, w + 3), ordered_pair(2, 1, 0))))),
        )
    )
    unique = All(Imp(value(f + 3, 2, 0), Eq(0, 1)))
    total = All(
        Imp(
            Mem(0, w + 1),
            Ex(Conj(Mem(0, w + 2), Conj(value(f + 2, 1, 0), unique))),
        )
    )
    return Conj(pairs, total)


def agree(a: int, b: int, k: int) -> Formula:
    return All(Imp(Mem(0, k + 1), All(iff(value(a + 2, 1, 0), value(b + 2, 1, 0)))))


def weak_continuity_formula(r: Formula) -> Formula:
    total = All(Imp(sequence(0, 1), Ex(Conj(Mem(0, 2), r))))
    at_b = ren(lambda n: 1 if n == 0 else (0 if n == 1 else n + 2), r)
    local_answer = All(Imp(sequence(0, 4), Imp(agree(3, 0, 2), at_b)))
    continuous = All(
        Imp(sequence(0, 1), Ex(Conj(Mem(0, 2), Ex(Conj(Mem(0, 3), local_answer)))))
    )
    return All(Imp(omega(0), Imp(total, continuous)))


# --- Axioms ---


AXIOM_LABELS = {
    "extensionality": "Extensionality",
    "empty": "Empty Set",
    "pairing": "Pairing",
    "union": "Union",
    "powerset": "Powerset",
    "infinity": "Infinity",
    "separation": "Separation",
    "collection": "Collection",
    "setInduction": "Set Induction",
    "weakContinuity": "WC-N",
}

FIXED_AXIOMS: dict[str, Formula] = {
    "extensionality": All(All(Imp(All(iff(Mem(0, 2), Mem(0, 1))), Eq(1, 0)))),
    "empty": Ex(All(neg(Mem(0, 1)))),
    "pairing": All(All(Ex(All(iff(Mem(0, 1), Disj(Eq(0, 3), Eq(0, 2))))))),
    "union": All(Ex(All(iff(Mem(0, 1), Ex(Conj(Mem(0, 3), Mem(1, 0))))))),
    "powerset": All(Ex(All(iff(Mem(0, 1), All(Imp(Mem(0, 1), Mem(0, 3))))))),
    "infinity": Ex(inductive_set(0)),
}


@dataclass(frozen=True, slots=True)
class Axiom:
    kind: str
    param: Formula | None = None

    def label(self) -> str:
        return AXIOM_LABELS[self.kind]

    def text(self) -> str:
        if self.param is None:
            return self.label()
        args = {
            "separation": ("z", "A"),
            "collection": ("y", "x", "A"),
            "setInduction": ("x",),
            "weakContinuity": ("n", "a", "ω"),
        }[self.kind]
        named = formula_text(self.param, args=args)
        return f"{self.label()} for {named} [{formula_text(self.param)}]"

    def formula(self) -> Formula:
        if self.param is None:
            return FIXED_AXIOMS[self.kind]
        if self.kind == "separation":
            return All(
                Ex(
                    All(
                        iff(
                            Mem(0, 1),
                            Conj(Mem(0, 2), ren(lift_ren(lambda n: n + 1), self.param)),
                        )
                    )
                )
            )
        if self.kind == "collection":
            cover = All(Imp(Mem(0, 1), Ex(self.param)))
            r_prime = ren(lift_ren(lift_ren(lambda n: n + 1)), self.param)
            return All(
                Imp(
                    cover,
                    Ex(All(Imp(Mem(0, 2), Ex(Conj(Mem(0, 2), r_prime))))),
                )
            )
        if self.kind == "setInduction":
            ih = All(Imp(Mem(0, 1), ren(lift_ren(lambda n: n + 1), self.param)))
            return Imp(All(Imp(ih, self.param)), All(self.param))
        if self.kind == "weakContinuity":
            return weak_continuity_formula(self.param)
        raise AssertionError(f"unexpected axiom: {self!r}")


# --- Proofs ---


class Proof:
    pass


@dataclass(frozen=True, slots=True)
class Hyp(Proof):
    index: int


@dataclass(frozen=True, slots=True)
class Ax(Proof):
    a: Axiom


@dataclass(frozen=True, slots=True)
class Absurd(Proof):
    goal: Formula
    d: Proof


@dataclass(frozen=True, slots=True)
class ImpI(Proof):
    premise: Formula
    body: Proof


@dataclass(frozen=True, slots=True)
class ImpE(Proof):
    f: Proof
    x: Proof


@dataclass(frozen=True, slots=True)
class AndI(Proof):
    l: Proof
    r: Proof


@dataclass(frozen=True, slots=True)
class AndL(Proof):
    d: Proof


@dataclass(frozen=True, slots=True)
class AndR(Proof):
    d: Proof


@dataclass(frozen=True, slots=True)
class OrL(Proof):
    right: Formula
    d: Proof


@dataclass(frozen=True, slots=True)
class OrR(Proof):
    left: Formula
    d: Proof


@dataclass(frozen=True, slots=True)
class OrE(Proof):
    d: Proof
    l: Proof
    r: Proof


@dataclass(frozen=True, slots=True)
class AllI(Proof):
    body: Proof


@dataclass(frozen=True, slots=True)
class AllE(Proof):
    i: int
    d: Proof


@dataclass(frozen=True, slots=True)
class ExI(Proof):
    body: Formula
    witness: int
    d: Proof


@dataclass(frozen=True, slots=True)
class ExE(Proof):
    goal: Formula
    existence: Proof
    branch: Proof


@dataclass(frozen=True, slots=True)
class EqRefl(Proof):
    i: int


@dataclass(frozen=True, slots=True)
class EqSubst(Proof):
    body: Formula
    e: Proof
    d: Proof


@dataclass(frozen=True, slots=True)
class Fresh(Proof):
    goal: Formula
    d: Proof


def axiom_nodes(d: Proof) -> list[Axiom]:
    if isinstance(d, Ax):
        return [d.a]
    if isinstance(d, (Hyp, EqRefl)):
        return []
    if isinstance(d, (Absurd, AndL, AndR, OrL, OrR, AllE, ExI, Fresh)):
        return axiom_nodes(d.d)
    if isinstance(d, (ImpI, AllI)):
        return axiom_nodes(d.body)
    if isinstance(d, ImpE):
        return axiom_nodes(d.f) + axiom_nodes(d.x)
    if isinstance(d, AndI):
        return axiom_nodes(d.l) + axiom_nodes(d.r)
    if isinstance(d, ExE):
        return axiom_nodes(d.existence) + axiom_nodes(d.branch)
    if isinstance(d, EqSubst):
        return axiom_nodes(d.e) + axiom_nodes(d.d)
    if isinstance(d, OrE):
        return axiom_nodes(d.d) + axiom_nodes(d.l) + axiom_nodes(d.r)
    raise AssertionError(f"unexpected proof: {d!r}")


def distinct_axioms(d: Proof) -> list[Axiom]:
    seen: list[Axiom] = []
    for a in axiom_nodes(d):
        if a not in seen:
            seen.append(a)
    return seen


def format_report(theory: Theory, d: Proof) -> str:
    def fmt(sep: str, items: list[str]) -> str:
        if not items:
            return " none"
        return sep + ("," + sep).join(items)

    permitted = fmt(" ", theory.permitted())
    used = fmt("\n  ", [a.text() for a in distinct_axioms(d)])
    return f"permitted axioms:{permitted}\naxiom instances used:{used}"


# --- Checker ---


def _check_scope(depth: int, p: Formula) -> None:
    if not wf_at(depth, p):
        raise ReplayError(f"formula has an unbound variable at depth {depth}")


def _variable_at(depth: int, i: int) -> None:
    if i >= depth:
        raise ReplayError(f"variable {i} is out of scope at depth {depth}")


def infer(theory: Theory, depth: int, gamma: tuple[Formula, ...], d: Proof) -> Formula:
    if isinstance(d, Hyp):
        if d.index < len(gamma):
            return gamma[d.index]
        raise ReplayError("unbound hypothesis")
    if isinstance(d, Ax):
        if theory.allows(d.a):
            f = d.a.formula()
            _check_scope(depth, f)
            return f
        if theory is Theory.LOGIC:
            raise ReplayError("set axiom in pure logic")
        raise ReplayError("weak continuity requires izf with brouwer")
    if isinstance(d, Absurd):
        _check_scope(depth, d.goal)
        if infer(theory, depth, gamma, d.d) != BOT:
            raise ReplayError("expected falsity")
        return d.goal
    if isinstance(d, ImpI):
        _check_scope(depth, d.premise)
        q = infer(theory, depth, (d.premise,) + gamma, d.body)
        return Imp(d.premise, q)
    if isinstance(d, ImpE):
        fn = infer(theory, depth, gamma, d.f)
        if not isinstance(fn, Imp):
            raise ReplayError("expected implication")
        arg = infer(theory, depth, gamma, d.x)
        if arg != fn.p:
            raise ReplayError("implication premise mismatch")
        return fn.q
    if isinstance(d, AndI):
        return Conj(infer(theory, depth, gamma, d.l), infer(theory, depth, gamma, d.r))
    if isinstance(d, AndL):
        pair = infer(theory, depth, gamma, d.d)
        if not isinstance(pair, Conj):
            raise ReplayError("expected conjunction")
        return pair.p
    if isinstance(d, AndR):
        pair = infer(theory, depth, gamma, d.d)
        if not isinstance(pair, Conj):
            raise ReplayError("expected conjunction")
        return pair.q
    if isinstance(d, OrL):
        _check_scope(depth, d.right)
        return Disj(infer(theory, depth, gamma, d.d), d.right)
    if isinstance(d, OrR):
        _check_scope(depth, d.left)
        return Disj(d.left, infer(theory, depth, gamma, d.d))
    if isinstance(d, OrE):
        disj = infer(theory, depth, gamma, d.d)
        if not isinstance(disj, Disj):
            raise ReplayError("expected disjunction")
        u = infer(theory, depth, (disj.p,) + gamma, d.l)
        v = infer(theory, depth, (disj.q,) + gamma, d.r)
        if v != u:
            raise ReplayError("case conclusions differ")
        return u
    if isinstance(d, AllI):
        shifted = tuple(shift(h) for h in gamma)
        return All(infer(theory, depth + 1, shifted, d.body))
    if isinstance(d, AllE):
        _variable_at(depth, d.i)
        univ = infer(theory, depth, gamma, d.d)
        if not isinstance(univ, All):
            raise ReplayError("expected universal quantifier")
        return inst(univ.body, d.i)
    if isinstance(d, ExI):
        _check_scope(depth + 1, d.body)
        _variable_at(depth, d.witness)
        q = infer(theory, depth, gamma, d.d)
        if q != inst(d.body, d.witness):
            raise ReplayError("witness does not establish existential body")
        return Ex(d.body)
    if isinstance(d, ExE):
        _check_scope(depth, d.goal)
        ex = infer(theory, depth, gamma, d.existence)
        if not isinstance(ex, Ex):
            raise ReplayError("expected existential quantifier")
        shifted = tuple(shift(h) for h in gamma)
        q = infer(theory, depth + 1, (ex.body,) + shifted, d.branch)
        if q != shift(d.goal):
            raise ReplayError("existential branch must prove the shifted goal")
        return d.goal
    if isinstance(d, EqRefl):
        _variable_at(depth, d.i)
        return Eq(d.i, d.i)
    if isinstance(d, EqSubst):
        _check_scope(depth + 1, d.body)
        eq = infer(theory, depth, gamma, d.e)
        if not isinstance(eq, Eq):
            raise ReplayError("expected equality")
        q = infer(theory, depth, gamma, d.d)
        if q != inst(d.body, eq.i):
            raise ReplayError("equality substitution premise mismatch")
        return inst(d.body, eq.j)
    if isinstance(d, Fresh):
        _check_scope(depth, d.goal)
        shifted = tuple(shift(h) for h in gamma)
        p = infer(theory, depth + 1, shifted, d.d)
        if p != shift(d.goal):
            raise ReplayError("fresh parameter must not escape")
        return d.goal
    raise AssertionError(f"unexpected proof: {d!r}")


def check(theory: Theory, goal: Formula, d: Proof) -> None:
    _check_scope(0, goal)
    inferred = infer(theory, 0, (), d)
    if inferred != goal:
        raise ReplayError("proof conclusion differs from expected statement")


# --- Untrusted JSON loading and strict decoding ---


def check_json_depth(text: str, max_depth: int) -> None:
    """Iterative pre-scan to reject deeply nested JSON before parsing."""
    depth = 0
    in_string = False
    escaped = False
    for ch in text:
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
        else:
            if ch == '"':
                in_string = True
            elif ch in "{[":
                depth += 1
                if depth > max_depth:
                    raise ReplayError(f"JSON nesting exceeds limit ({max_depth})")
            elif ch in "}]":
                depth -= 1
                if depth < 0:
                    raise ReplayError("malformed JSON")


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise ReplayError(f"duplicate JSON field: {key}")
        obj[key] = val
    return obj


def _reject_constant(token: str) -> Any:
    raise ReplayError(f"non-standard JSON constant: {token}")


def parse_json_text(text: str, max_depth: int = DEFAULT_MAX_DEPTH) -> Any:
    if max_depth < 1 or max_depth > HARD_MAX_DEPTH:
        raise ReplayError(f"nesting limit must be between 1 and {HARD_MAX_DEPTH}")
    check_json_depth(text, max_depth)
    try:
        return json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys,
            parse_constant=_reject_constant,
        )
    except (json.JSONDecodeError, ValueError) as exc:
        msg = exc.msg if isinstance(exc, json.JSONDecodeError) else str(exc)
        raise ReplayError(f"malformed JSON: {msg}") from None


def read_json_file(
    path: pathlib.Path,
    max_bytes: int = DEFAULT_MAX_BYTES,
    max_depth: int = DEFAULT_MAX_DEPTH,
) -> Any:
    if max_bytes < 1:
        raise ReplayError("size limit must be positive")
    try:
        pre = os.stat(path)
        if not stat.S_ISREG(pre.st_mode):
            raise ReplayError(f"expected a regular file: {path}")
        with open(path, "rb") as f:
            st = os.fstat(f.fileno())
            if not stat.S_ISREG(st.st_mode):
                raise ReplayError(f"expected a regular file: {path}")
            raw = f.read(max_bytes + 1)
    except OSError as exc:
        raise ReplayError(f"cannot read {path}: {exc.strerror or exc}") from None
    if len(raw) > max_bytes:
        raise ReplayError(f"input exceeds size limit ({max_bytes} bytes)")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise ReplayError("input is not valid UTF-8") from None
    return parse_json_text(text, max_depth=max_depth)


def _decode_nat(val: Any) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
        raise ReplayError("expected non-negative integer")
    return val


def _expect_object(val: Any, keys: frozenset[str], what: str) -> dict[str, Any]:
    if not isinstance(val, dict) or set(val.keys()) != keys:
        raise ReplayError(f"malformed {what}")
    return val


def _expect_variant(val: Any, what: str) -> tuple[str, Any]:
    if not isinstance(val, dict) or len(val) != 1:
        raise ReplayError(f"malformed {what}")
    return next(iter(val.items()))


def decode_formula(val: Any) -> Formula:
    if val == "bot":
        return BOT
    tag, payload = _expect_variant(val, "formula")
    if tag == "mem":
        fields = _expect_object(payload, frozenset({"i", "j"}), "mem formula")
        return Mem(_decode_nat(fields["i"]), _decode_nat(fields["j"]))
    if tag == "eq":
        fields = _expect_object(payload, frozenset({"i", "j"}), "eq formula")
        return Eq(_decode_nat(fields["i"]), _decode_nat(fields["j"]))
    if tag == "imp":
        fields = _expect_object(payload, frozenset({"p", "q"}), "imp formula")
        return Imp(decode_formula(fields["p"]), decode_formula(fields["q"]))
    if tag == "conj":
        fields = _expect_object(payload, frozenset({"p", "q"}), "conj formula")
        return Conj(decode_formula(fields["p"]), decode_formula(fields["q"]))
    if tag == "disj":
        fields = _expect_object(payload, frozenset({"p", "q"}), "disj formula")
        return Disj(decode_formula(fields["p"]), decode_formula(fields["q"]))
    if tag == "all":
        fields = _expect_object(payload, frozenset({"body"}), "all formula")
        return All(decode_formula(fields["body"]))
    if tag == "ex":
        fields = _expect_object(payload, frozenset({"body"}), "ex formula")
        return Ex(decode_formula(fields["body"]))
    raise ReplayError(f"unknown formula constructor: {tag}")


def decode_axiom(val: Any) -> Axiom:
    if isinstance(val, str):
        if val in FIXED_AXIOMS:
            return Axiom(val)
        raise ReplayError(f"unknown axiom: {val}")
    tag, payload = _expect_variant(val, "axiom")
    if tag in ("separation", "setInduction"):
        fields = _expect_object(payload, frozenset({"predicate"}), f"{tag} axiom")
        return Axiom(tag, decode_formula(fields["predicate"]))
    if tag in ("collection", "weakContinuity"):
        fields = _expect_object(payload, frozenset({"relation"}), f"{tag} axiom")
        return Axiom(tag, decode_formula(fields["relation"]))
    raise ReplayError(f"unknown axiom constructor: {tag}")


def decode_proof(val: Any) -> Proof:
    tag, payload = _expect_variant(val, "proof")
    if tag == "hyp":
        fields = _expect_object(payload, frozenset({"index"}), "hyp proof")
        return Hyp(_decode_nat(fields["index"]))
    if tag == "ax":
        fields = _expect_object(payload, frozenset({"a"}), "ax proof")
        return Ax(decode_axiom(fields["a"]))
    if tag == "absurd":
        fields = _expect_object(payload, frozenset({"goal", "d"}), "absurd proof")
        return Absurd(decode_formula(fields["goal"]), decode_proof(fields["d"]))
    if tag == "impI":
        fields = _expect_object(payload, frozenset({"premise", "body"}), "impI proof")
        return ImpI(decode_formula(fields["premise"]), decode_proof(fields["body"]))
    if tag == "impE":
        fields = _expect_object(payload, frozenset({"f", "x"}), "impE proof")
        return ImpE(decode_proof(fields["f"]), decode_proof(fields["x"]))
    if tag == "andI":
        fields = _expect_object(payload, frozenset({"l", "r"}), "andI proof")
        return AndI(decode_proof(fields["l"]), decode_proof(fields["r"]))
    if tag == "andL":
        fields = _expect_object(payload, frozenset({"d"}), "andL proof")
        return AndL(decode_proof(fields["d"]))
    if tag == "andR":
        fields = _expect_object(payload, frozenset({"d"}), "andR proof")
        return AndR(decode_proof(fields["d"]))
    if tag == "orL":
        fields = _expect_object(payload, frozenset({"right", "d"}), "orL proof")
        return OrL(decode_formula(fields["right"]), decode_proof(fields["d"]))
    if tag == "orR":
        fields = _expect_object(payload, frozenset({"left", "d"}), "orR proof")
        return OrR(decode_formula(fields["left"]), decode_proof(fields["d"]))
    if tag == "orE":
        fields = _expect_object(payload, frozenset({"d", "l", "r"}), "orE proof")
        return OrE(
            decode_proof(fields["d"]),
            decode_proof(fields["l"]),
            decode_proof(fields["r"]),
        )
    if tag == "allI":
        fields = _expect_object(payload, frozenset({"body"}), "allI proof")
        return AllI(decode_proof(fields["body"]))
    if tag == "allE":
        fields = _expect_object(payload, frozenset({"i", "d"}), "allE proof")
        return AllE(_decode_nat(fields["i"]), decode_proof(fields["d"]))
    if tag == "exI":
        fields = _expect_object(payload, frozenset({"body", "witness", "d"}), "exI proof")
        return ExI(
            decode_formula(fields["body"]),
            _decode_nat(fields["witness"]),
            decode_proof(fields["d"]),
        )
    if tag == "exE":
        fields = _expect_object(
            payload, frozenset({"goal", "existence", "branch"}), "exE proof"
        )
        return ExE(
            decode_formula(fields["goal"]),
            decode_proof(fields["existence"]),
            decode_proof(fields["branch"]),
        )
    if tag == "eqRefl":
        fields = _expect_object(payload, frozenset({"i"}), "eqRefl proof")
        return EqRefl(_decode_nat(fields["i"]))
    if tag == "eqSubst":
        fields = _expect_object(payload, frozenset({"body", "e", "d"}), "eqSubst proof")
        return EqSubst(
            decode_formula(fields["body"]),
            decode_proof(fields["e"]),
            decode_proof(fields["d"]),
        )
    if tag == "fresh":
        fields = _expect_object(payload, frozenset({"goal", "d"}), "fresh proof")
        return Fresh(decode_formula(fields["goal"]), decode_proof(fields["d"]))
    raise ReplayError(f"unknown proof constructor: {tag}")


DOCUMENT_KEYS = frozenset({"format", "logic", "theory", "statement", "proof"})


def check_document(theory: Theory, expected_goal: Formula, doc: Any) -> Proof:
    """Validate the full envelope, statement match, theory header and derivation."""
    if not isinstance(doc, dict) or "proof" not in doc or "statement" not in doc:
        raise ReplayError("malformed certificate or wrong theory")
    proof = decode_proof(doc["proof"])
    stmt = decode_formula(doc["statement"])
    if stmt != expected_goal:
        raise ReplayError("certificate statement differs from expected statement")
    if (
        set(doc.keys()) != DOCUMENT_KEYS
        or doc["format"] != FORMAT
        or doc["logic"] != LOGIC
        or doc["theory"] != theory.tag
    ):
        raise ReplayError("malformed certificate or wrong theory")
    check(theory, expected_goal, proof)
    return proof


def verify_files(
    theory: Theory,
    cert_path: pathlib.Path,
    stmt_path: pathlib.Path,
    max_bytes: int = DEFAULT_MAX_BYTES,
    max_depth: int = DEFAULT_MAX_DEPTH,
) -> Proof:
    doc = read_json_file(cert_path, max_bytes=max_bytes, max_depth=max_depth)
    stmt_json = read_json_file(stmt_path, max_bytes=max_bytes, max_depth=max_depth)
    expected = decode_formula(stmt_json)
    return check_document(theory, expected, doc)


# --- CLI ---


def _usage() -> int:
    print(
        "usage: replay.py [--max-bytes N] [--max-depth D] izf [with brouwer] CERT STMT",
        file=sys.stderr,
    )
    return 2


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    max_bytes = DEFAULT_MAX_BYTES
    max_depth = DEFAULT_MAX_DEPTH

    while args and args[0].startswith("--"):
        opt = args.pop(0)
        if opt in ("--max-bytes", "--max-depth"):
            if not args:
                return _usage()
            raw = args.pop(0)
            try:
                val = int(raw)
            except ValueError:
                return _usage()
            if val < 1:
                return _usage()
            if opt == "--max-bytes":
                max_bytes = val
            else:
                max_depth = val
        else:
            return _usage()

    if len(args) == 5 and args[:3] == ["izf", "with", "brouwer"]:
        theory = Theory.IZF_BROUWER
        cert_arg, stmt_arg = args[3], args[4]
    elif len(args) == 3 and args[0] == "izf":
        theory = Theory.IZF
        cert_arg, stmt_arg = args[1], args[2]
    else:
        return _usage()

    try:
        proof = verify_files(
            theory,
            pathlib.Path(cert_arg),
            pathlib.Path(stmt_arg),
            max_bytes=max_bytes,
            max_depth=max_depth,
        )
    except ReplayError as exc:
        print(f"REJECTED: {exc}", file=sys.stderr)
        return 1

    print(f"ACCEPTED logic={LOGIC} theory={theory.tag}")
    print(format_report(theory, proof))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
