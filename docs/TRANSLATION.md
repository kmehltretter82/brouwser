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
2. **Proof.** `#certify_theorem` translates the elaborated proof term by
   default. Add `from transferCertificate` to supply a proof instead.
   That mode checks the supplied goal against the derived goal and makes
   no claim about how the original Lean proof was constructed.
3. **Replay.** The checker receives the derived goal, candidate proof and
   caller's theory. It checks a closed derivation and reports the axioms
   used in that derivation. Another proof could use fewer axioms.

The [worked example](../examples/README.md) exercises both modes. Keep
the [interpretation](COMPATIBILITY.md#what-should-a-verifier-trust) under
review. The translator itself has no formal correctness proof.

## Supported fragment

[Source.lean](../Brouwser/IZF/Source.lean) expects one leading carrier
`α : Type u` and zero or more unary predicate parameters. Sets D, A, B,
… represent the carrier and the extensions of the predicates on it.

| Source | Target |
| --- | --- |
| `P x` | x ∈ A |
| `∀ x : α, P x` | ∀ x, x ∈ D → x ∈ A |
| `∃ x : α, P x` | ∃ x, x ∈ D ∧ x ∈ A |
| Implication and conjunction | The corresponding first-order connectives |

D may be empty. Every assumption is retained, including unused premises.
[ProofTerm.lean](../Brouwser/IZF/ProofTerm.lean) supports local assumptions,
lambda abstraction, application, conjunction introduction and projections,
`Exists.intro` and `Exists.elim` with an explicit branch. Inside that branch
one target hypothesis provides both the witness's domain bound and its
property. Nested branches must keep the older witnesses in scope.

Direct translation rejects axiom dependencies, including placeholders,
and unsupported constants. Even a call to a simple helper such as `id`
can stop the proof pass. Such a failure concerns the translator's coverage.
It leaves open whether a constructive proof exists.

## Export and replay

Use distinct output files in an existing directory.

```lean
#certify_theorem Brouwser.Examples.transfer using izf to "transfer.json" "transfer.stmt.json"
```

Run the following command at the Brouwser repository root with paths to
the files. For an audit, provide a separately reviewed statement.

```sh
scripts/brouwser izf check transfer.json transfer.stmt.json
```

This reuses the Lean checker. The JSON files preserve the existing
`lean2zfc.izf.v1` format. The translation method appears in the command
report and is outside that format.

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
