# Replaying the worked examples

Ten ordinary Lean 4 theorems produce certificates automatically. Each
source file has no imports. Each companion imports the source through a
symbolic link under `BrouwserTests/`. In another project, import the source
module directly as in the [consumer project](../tests/consumer/Certify.lean).

| Source | Companion | Proof method and set axioms used |
| --- | --- | --- |
| [Transfer](Transfer.lean) | [TransferIZF](TransferIZF.lean) | Direct and supplied, pure logic |
| [Complement](Complement.lean) | [ComplementIZF](ComplementIZF.lean) | Direct and supplied, Separation |
| [Singleton](Singleton.lean) | [SingletonIZF](SingletonIZF.lean) | Direct, Pairing |
| [Image](Image.lean) | [ImageIZF](ImageIZF.lean) | Direct, Collection and Separation |
| [EmptyUnit](EmptyUnit.lean) | [EmptyUnitIZF](EmptyUnitIZF.lean) | Constructed, Empty Set and for Unit also Pairing |
| [Graphs](Graphs.lean) | [GraphsIZF](GraphsIZF.lean) | Four direct proofs, pure logic with a graph premise |

## Reproduce the local checks

Start at the **Brouwser repository root** with a Leap installation for
Lean 4.36.0. The verified setup used Leap 4.36-0.20.

```sh
leap build --wfail
for name in Transfer Complement Singleton Image EmptyUnit Graphs; do
  leap lean "examples/$name.lean"
  leap lean "examples/${name}IZF.lean"
done
python3 tests/test_package.py Examples
```

Transfer and Complement each check a supplied certificate and a direct
translation of the Lean proof.

```lean
#certify_theorem transfer using izf from transferCertificate
#certify_theorem transfer using izf
```

For `transfer`, both checks report `α ↦ D, P ↦ A, Q ↦ B` and
`axiom instances used: none`, and `transferDerivation` confirms the proof
checks under `.logic`.

For `complement`, the source theorem is

```lean
theorem complement {α : Type u} (P : α → Prop) :
    ∃ Q : α → Prop, ∀ x, Q x ↔ ¬ P x :=
  ⟨fun x => ¬ P x, fun _ => Iff.rfl⟩
```

Its target formula represents `α` by $D$, `P` by $A$, and the existentially
quantified predicate `Q` by a subset $B \subseteq D$:

$$
\forall D,\ \forall A,\ \exists B,\
(\forall z,\ z \in B \to z \in D) \land
(\forall x,\ x \in D \to (x \in B \leftrightarrow \neg(x \in A))).
$$

The hand-written certificate and the direct translation have the same
axiom report under `izf`.

```text
axiom instances used:
  Separation for z ∈ param0 → ⊥ [#0 ∈ #2 → ⊥]
```

Checking the same derivation under pure logic (`.logic`) fails with
`set axiom in pure logic`.

## Read the new targets

The following formulas abbreviate `∀ x, x ∈ D → …` as `∀ x ∈ D, …` and
`∃ x, x ∈ D ∧ …` as `∃ x ∈ D, …`. The [Lean tests](../BrouwserTests/SetExamples.lean)
spell out the expected first-order targets separately from the translator.

- **Singleton** proves `∀ D, ∀ a ∈ D, ∃ S ⊆ D, ∀ z ∈ D, z ∈ S ↔ z = a`.
  Pairing a with itself suffices. The input bound supplies the proof that
  S is contained in D. This differs from the unbounded CLI fixture named
  `singleton`.
- **Image** proves `∀ D F, Graph(F,D) → ∃ S ⊆ D, ∀ z ∈ D, z ∈ S ↔ ∃ x ∈ D, (x,z) ∈ F`.
  Here F is the graph of an endofunction on D. The proof collects outputs
  and removes extra members by Separation. It also works when D is empty.
- **Empty elimination** exhibits an empty D and proves `∀ x ∈ D, ⊥`.
  The representation and the translated property coincide in this example.
- **Unit uniqueness** exhibits D = {∅} and proves `∃ a ∈ D, ∀ b ∈ D, b = a`.
  Both of these closed examples use goal-directed proof construction.

All four graph targets begin with `∀ D F, Graph(F,D) →`. The premise says
that F consists of ordered pairs in D × D and gives a unique output for
each input in D. Write `V(x,y)` for `(x,y) ∈ F`.

| Declaration | Remaining target |
| --- | --- |
| `graphTotal` | ∀ x ∈ D, ∃ y ∈ D, V(x,y) |
| `graphUnique` | ∀ x,y,z ∈ D, V(x,y) → V(x,z) → y = z |
| `graphTransport` | ∀ x,y,z ∈ D, x = y → V(x,z) → V(y,z) |
| `graphPreimage` | ∀ x,y ∈ D, V(x,y) → ∃ z ∈ D, V(z,y) |

## Read the witness certificate

The formulas use de Bruijn indices. The innermost variable has index zero.
In `TransferIZF.lean`, the three outer quantifiers introduce $D$, $A$, then $B$.

| Point in the proof | Variables from index zero | What to check |
| --- | --- | --- |
| Body of a premise | $x,B,A,D$ | The same $x$ is used for membership in both sets. |
| After opening the existential | $x,B,A,D$ | Hypothesis zero contains both $x ∈ D$ and $x ∈ A$. |
| Template for the new existential | $y,x,B,A,D$ | The goal for $y$ requires membership in $D$ and $B$. Witness zero in the surrounding context is $x$. |

## Negative tests

- In a copy of `TransferIZF.lean`, replacing `inB` with `inA` in the final
  `.andI inD inB` fails because the witness does not establish membership in $B$.
- Keeping `transferCertificate` while changing the source conclusion to
  `∃ x, P x` fails with `certificate statement differs from source`.
- In a copy of `ComplementIZF.lean`, dropping the explicit carrier bound
  `subsetD` (`∀ z, z ∈ B → z ∈ D`) fails with
  `certificate statement differs from source`, and checking `complementProof`
  (or the directly translated proof) under `.logic` fails with
  `set axiom in pure logic`.
- For Singleton, Image, Empty and Unit the integration suite substitutes
  Union for a required axiom in the proof. For each graph example it
  changes the graph premise of the proof to falsity. Both checkers must
  reject the damaged proof against the original statement.

## Measured certificate sizes and independent replay

Each row uses automatic export in `lean2zfc.izf.v1` and the arithmetic
mean of 20 runs of `python3 scripts/replay.py izf CERT STMT`, including
interpreter startup and reporting (Python 3.15.2 on macOS 14.8.9 arm64).
Timings measure this run and will vary with machine load.

| Declaration | Certificate | Statement | Standalone replay |
| --- | ---: | ---: | ---: |
| `complement` | 2,799 B | 396 B | 54.6 ms |
| `emptyElim` | 865 B | 161 B | 53.2 ms |
| `graphPreimage` | 11,365 B | 5,578 B | 47.3 ms |
| `graphTotal` | 10,426 B | 4,500 B | 45.0 ms |
| `graphTransport` | 11,457 B | 5,617 B | 45.2 ms |
| `graphUnique` | 11,860 B | 5,617 B | 48.4 ms |
| `image` | 33,034 B | 5,773 B | 54.7 ms |
| `singleton` | 3,940 B | 386 B | 44.5 ms |
| `transfer` | 1,197 B | 364 B | 42.9 ms |
| `unitUnique` | 3,762 B | 426 B | 43.4 ms |

The supplied Transfer certificate is byte-identical to the automatic one.
The supplied Complement proof produced a 2,061 B certificate for the same
396 B statement in the earlier run (about 49 ms per replay).

See the [translation guide](../docs/TRANSLATION.md) and
[certificate format specification](../docs/FORMAT.md) for export and replay.
