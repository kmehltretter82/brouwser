# Replaying the witness example

[Transfer.lean](Transfer.lean) is an ordinary Lean 4 theorem with no imports.
[TransferIZF.lean](TransferIZF.lean) imports it through the repository's
`BrouwserTests/Transfer.lean` symbolic link. In your own project, import
the original module directly as in the [consumer example](../tests/consumer/Certify.lean).

## Reproduce the local check

Start at the **Brouwser repository root** with a Leap installation for
Lean 4.36.0. The verified setup used Leap 4.36-0.20.

```sh
leap lean examples/Transfer.lean
leap lean examples/TransferIZF.lean
```

Both checks should finish successfully. The companion runs two commands.

```lean
#certify_theorem transfer using izf from transferCertificate
#certify_theorem transfer using izf
```

The first compares the supplied statement with the translation of the
theorem type before checking the hand-written proof. The second translates
the proof term. Both show the mapping `α ↦ D, P ↦ A, Q ↦ B`, the formula and
the same verdict.

```text
Brouwser.Examples.transfer accepted logic=intuitionistic theory=izf
permitted axioms: Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Separation, Collection, Set Induction
axiom instances used: none
```

The file also contains a theorem called `transferDerivation`. Its target
uses `.logic`, so even a set axiom would cause that check to fail.

## Read the certificate

The formulas use de Bruijn indices. The innermost variable has index zero.
The three outer quantifiers introduce $D$, $A$, then $B$.

| Point in the proof | Variables from index zero | What to check |
| --- | --- | --- |
| Body of a premise | $x,B,A,D$ | The same $x$ is used for membership in both sets. |
| After opening the existential | $x,B,A,D$ | Hypothesis zero contains both $x ∈ D$ and $x ∈ A$. |
| Template for the new existential | $y,x,B,A,D$ | The goal for $y$ requires membership in $D$ and $B$. Witness zero in the surrounding context is $x$. |

For a negative test, replace `inB` with `inA` in the final `.andI inD inB`
of a copy. Checking the companion should now fail because the
witness lacks the requested proof of membership in $B$.

For a second negative test, keep the old certificate but change the source
conclusion to `∃ x, P x` and the proof to `h`. The new theorem is valid, yet
the supplied certificate fails with `certificate statement differs from source`.
The [integration suite](../tests/test_package.py) tests this in a temporary
file and compares both exported certificates byte for byte.

See the [translation guide](../docs/TRANSLATION.md) for export and replay.
