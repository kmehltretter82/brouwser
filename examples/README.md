# Replaying the witness example

[Transfer.lean](Transfer.lean) is an ordinary Lean 4 theorem with no imports.
[TransferIZF.lean](TransferIZF.lean) is its hand-written companion. The second
file imports the checker from this package. It does not read the first file.
Checking both lets us test the proof while the automatic translator is still
under design.

## Reproduce the local check

Start at the **Brouwser repository root** with a Leap installation for
Lean 4.36.0. The verified setup used Leap 4.36-0.20.

```sh
leap lean examples/Transfer.lean
leap lean examples/TransferIZF.lean
```

Both checks should finish successfully. The companion should report

```text
transferCertificate accepted logic=intuitionistic theory=izf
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

Changing only the original theorem leaves the hand-written certificate
unchanged. Catching that mismatch automatically is the first source
correspondence milestone in the [plan](../PLAN.md).
