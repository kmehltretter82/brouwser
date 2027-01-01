# Brouwser

*An intuitionistic proof assistant.*

*Tertium non importatur.*

Brouwser translates a small fragment of Lean 4 into **intuitionistic
Zermelo–Fraenkel set theory (IZF)**. Select a theorem in a companion file,
inspect its first-order statement and replay a proof under an explicit
choice of axioms. The original source stays usable on its own.

**Status — early prototype.** The [translator](docs/TRANSLATION.md) handles
one carrier, unary predicates, implication, conjunction and quantifiers over
the carrier. It can translate the witness example directly or check a
hand-written proof of the derived statement. The checker uses the
[calculus from lean2zfc](docs/UPSTREAM.md). General Lean translation and
replay independent of Lean or Leap remain open.

## One witness, two proofs

Suppose every object satisfying `P` also satisfies `Q`. Given a witness for
`P`, which object can we use as a witness for `Q`? The same one.

```lean
universe u

theorem transfer {α : Type u} (P Q : α → Prop)
    (step : ∀ x, P x → Q x) (h : ∃ x, P x) : ∃ x, Q x :=
  h.elim fun x hx => ⟨x, step x hx⟩
```

[Transfer.lean](examples/Transfer.lean) needs only the Lean 4 prelude.
[TransferIZF.lean](examples/TransferIZF.lean) checks both a hand-written
certificate and the translation of this proof. A set $D$ represents the carrier.
On $D$, membership in $A$ and $B$ represents the two predicates. For
arbitrary sets $D,A,B$, the goal is

$$
(\forall x\in D,\ x\in A \to x\in B) \to
(\exists x\in D,\ x\in A) \to
(\exists x\in D,\ x\in B).
$$

The proof takes the witness in $D$ from the second premise and applies the
first premise to it. This works even when the carrier may be empty. The
companion checks both proofs under IZF. Neither uses a set axiom.
Review the interpretation of the Lean parameters separately from replay.

In a [consumer project](tests/consumer/Certify.lean) with a module named
`Transfer`, use the following companion.

```lean
import Transfer
import Brouwser.IZF.Translate

#izf_statement Brouwser.Examples.transfer
#certify_theorem Brouwser.Examples.transfer using izf
```

[Run the example](examples/README.md) · [Read the plan](PLAN.md) ·
[Review the trust assumptions](docs/COMPATIBILITY.md)

## Use the checker

Add the package to a project on **Lean 4.36.0**, the one version tested so far.

```toml
[[require]]
name = "brouwser"
git = "https://github.com/kmehltretter82/brouwser"
rev = "main"
```

`import Brouwser` provides the formulas, the checker and its soundness
theorem. `import Brouwser.IZF.Command` adds `#certify`. Neither needs Mathlib.

```lean
import Brouwser.IZF.Command
import Brouwser.IZF.Examples
open Brouwser.IZF

def outside : Certificate := (Examples.outside, Examples.outsideProof)
#certify outside using izf
```

The report separates what the theory permits from what the proof uses.

```text
outside accepted logic=intuitionistic theory=izf
permitted axioms: Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Separation, Collection, Set Induction
axiom instances used:
  Separation for #0 ∈ #0 → ⊥
```

Here `#0` is the innermost variable, so the proof separates the sets that
do not contain themselves. To work on Brouwser itself, see
[how to run the tests](CONTRIBUTING.md#submit-a-change).

## Which foundations?

| Mode | What the checker permits |
| --- | --- |
| `izf` | Intuitionistic first-order logic with equality and the IZF axioms, including full Separation, Collection and Set Induction |
| `izf with brouwer` | IZF plus Brouwer's weak continuity principle for numbers (WC-N) |

The default target is plain IZF. The name is a nod to L. E. J. Brouwer.
His continuity principle is optional. For a numerical function on sequences
of natural numbers, it lets us prove that a finite prefix of each input
determines the output at that input. The prefix length may vary.

Neither mode includes general excluded middle or the axiom of choice.
The target language quantifies over sets and has no type universes. Lean 4
can still use universes while checking the source and the implementation.

## Can I keep using Lean 4 and Lake?

That is the intended workflow. Add Brouwser as a package and put
certification requests in a companion module. The original theorem file
still works without Brouwser. We also want the same source to work
with [Leap](https://github.com/zksecurity/leap), an alternative toolchain.
Users should need only one toolchain.

Our first compatibility target is **Lean 4.33.1**, the default environment
listed by [Prove2Me](https://prove2.me/faq) when this project started.
The package and the example were checked locally with Leap targeting
**Lean 4.36.0**. Validation on 4.33.1 and with the standard Lean 4 toolchain
remains open. A passing source build and a successful IZF replay answer
different questions. [See the compatibility plan](docs/COMPATIBILITY.md).

## Project

- [Development milestones and acceptance tests](PLAN.md)
- [How to contribute](CONTRIBUTING.md)
- [Code from lean2zfc](docs/UPSTREAM.md)
- [Apache License 2.0](LICENSE)

Brouwser is an independent research project. It has no official affiliation
with Lean FRO, zkSecurity or Prove2Me.
