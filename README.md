# Brouwser

*An intuitionistic proof assistant.*

*Tertium non importatur.*

Brouwser aims to certify theorems written in Lean 4 by constructing proofs
in **intuitionistic Zermelo–Fraenkel set theory (IZF)**. You keep your
`.lean` files, editor and Lake project. For each theorem it can certify,
Brouwser will produce a proof you can inspect and replay separately.

**Status — early prototype.** This repository contains a worked example and
the design for Brouwser. The working IZF checker lives in
[`lean2zfc`](https://github.com/kmehltretter82/lean2zfc/blob/e46430557aab5bb760c51089ebe24ff74b1d5523/docs/IZF.md).
The example pairs two hand-written proofs. Automatic translation and an
installable Brouwser package are planned.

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
[TransferIZF.lean](examples/TransferIZF.lean) gives a separate first-order
proof. A set $D$ represents the carrier. On $D$, membership in $A$ and $B$
represents the two predicates. For arbitrary sets $D,A,B$, the goal is

$$
(\forall x\in D,\ x\in A \to x\in B) \to
(\exists x\in D,\ x\in A) \to
(\exists x\in D,\ x\in B).
$$

The proof takes the witness in $D$ from the second premise and applies the
first premise to it. This works even when the carrier may be empty. The
companion checks the certificate under IZF and proves that intuitionistic
logic alone suffices for this example. The relationship between the two
statements is currently a human review step.

[Run the example](examples/README.md) · [Read the plan](PLAN.md) ·
[Review the trust assumptions](docs/COMPATIBILITY.md)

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

That is the intended workflow. You would add Brouwser as a package and put
certification requests in a companion module. The original theorem file
would still work without Brouwser. We also want the same source to work
with [Leap](https://github.com/zksecurity/leap), an alternative toolchain.
Users should need only one toolchain.

Our first compatibility target is **Lean 4.33.1**, the default environment
listed by [Prove2Me](https://prove2.me/faq) when this project started.
The current prototype example was checked locally with Leap targeting
**Lean 4.36.0**. Validation on 4.33.1 and with the standard Lean 4 toolchain
remains open. A passing source build and a successful IZF replay answer
different questions. [See the compatibility plan](docs/COMPATIBILITY.md).

## Project

- [Development milestones and acceptance tests](PLAN.md)
- [How to contribute](CONTRIBUTING.md)
- [Apache License 2.0](LICENSE)

Brouwser is an independent research project. It has no official affiliation
with Lean FRO, zkSecurity or Prove2Me.
