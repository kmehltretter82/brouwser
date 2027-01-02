# Translating a Lean theorem

Import the source module in a companion. The source needs no Brouwser
imports. For the [witness theorem](../examples/Transfer.lean), assuming
the module is called `Transfer`, the companion can contain just this code.

```lean
import Transfer
import Brouwser.IZF.Translate

#izf_statement Brouwser.Examples.transfer
#certify_theorem Brouwser.Examples.transfer using izf
```

## What each step checks

1. **Statement.** `#izf_statement` reads the elaborated theorem type. It
   prints the parameter mapping, the formula and the canonical JSON
   statement. It works even when the proof term lies outside the fragment.
2. **Proof.** For an arbitrary carrier, `#certify_theorem` translates the
   elaborated proof term. For Empty and Unit, it constructs a new proof of
   the target. Both automatic modes check the source for axiom dependencies.
   Add `from transferCertificate` to supply a proof. This last mode compares
   the goals without inspecting the original Lean proof.
3. **Replay.** The checker receives the derived goal, candidate proof and
   caller's theory. It checks a closed derivation and reports the axioms
   used in that derivation. Another proof could use fewer axioms.

The [worked examples](../examples/README.md) exercise all three modes. Keep
the [interpretation](COMPATIBILITY.md#what-should-a-verifier-trust) under
review. The translator itself has no formal correctness proof.

## Supported fragment

[Source.lean](../Brouwser/IZF/Source.lean) supports a leading carrier
`α : Type u` and zero or more unary predicates or endofunctions. D represents
the carrier. A, B, … represent the predicate extensions or function graphs
in declaration order.

| Source | Target |
| --- | --- |
| `P x` | x ∈ A |
| `f : α → α` as a leading parameter | ∀ F, Graph(F,D) → … |
| `f x = y` | (x,y) ∈ F |
| `x = y` (for `x y : α`) | x = y |
| `∀ x : α, P x` | ∀ x, x ∈ D → x ∈ A |
| `∃ x : α, P x` | ∃ x, x ∈ D ∧ x ∈ A |
| `∀ Q : α → Prop, φ Q` | ∀ Q, (∀ z, z ∈ Q → z ∈ D) → φ Q |
| `∃ Q : α → Prop, φ Q` | ∃ Q, (∀ z, z ∈ Q → z ∈ D) ∧ φ Q |
| `False`, `¬`, `→`, `∧`, `∨`, `↔` | The corresponding first-order connectives |

D may be empty. Every assumption is retained, including unused premises.
Only the leading carrier and unary predicate parameters become unrestricted
sets. Predicates quantified inside a proposition carry an explicit subset
bound `∀ z, z ∈ Q → z ∈ D`.

[ProofTerm.lean](../Brouwser/IZF/ProofTerm.lean) supports local assumptions,
lambda abstraction, application, falsity elimination (`False.elim`,
`False.rec`, `absurd`), conjunction and biconditional introduction/projections
(`And`, `Iff`, `Iff.rfl`), disjunction (`Or.inl`, `Or.inr`, `Or.elim`),
carrier equality transport (`rfl`/`Eq.refl`, `Eq.subst`, `Eq.rec`, `Eq.ndrec`,
`Eq.symm`, `Eq.trans`), and existential introduction/elimination over both
carrier elements and predicates. When `Exists.intro` supplies a definable
predicate `fun x => φ x` (or an unrestricted leading predicate parameter) for
`∃ Q : α → Prop, …`, the translator constructs a subset of `D`. The
[set witness rules](../Brouwser/IZF/SetWitness.lean) all provide the same
law `∀ z, z ∈ S ↔ z ∈ D ∧ φ(z)`. The translator rewrites the proof across
that equivalence. General predicates use **Separation**. The predicate
`fun z => z = a` uses **Pairing** at `a,a` and the existing proof of `a ∈ D`.
Inside `Exists.elim`, one target hypothesis provides both the witness's bound
and its property. Nested branches keep older witnesses in scope.

Direct translation rejects axiom dependencies, including placeholders,
and unsupported constants. Even a call to a simple helper such as `id`
can stop the proof pass. Such a failure concerns the translator's coverage.
It leaves open whether a constructive proof exists.

### Functions on one carrier

`Graph(F,D)` uses [Brouwer.sequence](../Brouwser/IZF/Brouwer.lean) with D
as its domain and codomain. Every member of F is a Kuratowski ordered pair
of elements of D. Each x in D has a unique output in D, with uniqueness
tested against every graph entry at x. This is a premise even for an unused
function parameter. D can be empty.

For element variables x and y, the translator reads `f x = y` as membership
of the ordered pair in the graph. It translates `⟨f x, rfl⟩` by opening the
output supplied by totality. For `hy.symm.trans hz` with common intermediate
term `f x`, it compares both given outputs with that unique output. General
function terms, nested applications, multiple carriers and equality between
functions remain outside the fragment.

For the predicate `fun z => ∃ x, f x = z`, **Collection** supplies a set
containing a unique output at each input. Uniqueness shows that every graph
output belongs to that set. **Separation** keeps exactly those elements
in D that have a preimage. This reports the axioms of the generated proof.
Since D already bounds the range, Separation on D alone would also suffice.

### Closed statements over Empty and Unit

The first quantifier identifies the concrete carrier. The target exhibits
a set D and proves both its representation and the bounded source property.
For Empty the representation says D has no members. For Unit it supplies
an empty set e with `∀ z, z ∈ D ↔ z = e`. The carrier is local to this
statement and contributes no inhabitant to an arbitrary type.

[Concrete.lean](../Brouwser/IZF/Concrete.lean) constructs the proof from
the goal. A universal statement over Empty follows by falsity elimination.
For Unit it supports bounded universal and existential quantification,
conjunction and equality of variables. It uses e as a witness and proves
equality by identifying each element with e. The command reports
`constructed proof` for these theorems. Unsupported goals produce a
diagnostic. Neither mode falls back to the other.

## Export and replay

Use distinct output files in an existing directory.

```lean
#certify_theorem Brouwser.Examples.transfer using izf to "transfer.json" "transfer.stmt.json"
```

Run either the Lean reference checker or the standalone Python 3 checker
(which requires no Lean or Leap installation; see [FORMAT.md](FORMAT.md))
with paths to the files. For an audit, provide a separately reviewed statement.

```sh
scripts/brouwser izf check transfer.json transfer.stmt.json
python3 scripts/replay.py izf transfer.json transfer.stmt.json
```

The JSON files preserve the `lean2zfc.izf.v1` format. The translation method
appears in the Lean command report and is outside that format.

## Lessons from Lean translation to Dedukti

[Lean4Less](https://radar.inria.fr/rapportsactivite/RA2025/deducteam/DEDUCTEAM-RA-2025.pdf)
makes some implicit conversions explicit before export.
[lean2dk](https://github.com/Deducteam/lean2dk) can select a declaration
and its dependencies. Its documented Dedukti experiment uses a patched
checker and stubs for some constants. Record the target theory, checker
and any extra assumptions alongside each result.

For Brouwser, translating a theorem means constructing a derivation in the
chosen set theory. Encoding Lean's rules inside another framework would
answer a different question. Keep unsupported constants visible and add
explicit rules with positive and negative tests as the fragment grows.
A future Dedukti experiment could encode the small IZF deduction rules
and replay the same proof tree under the same axiom policy.
