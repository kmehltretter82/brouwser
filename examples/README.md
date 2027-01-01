# Replaying the witness example

[Transfer.lean](Transfer.lean) is an ordinary Lean 4 theorem with no imports.
[TransferIZF.lean](TransferIZF.lean) is its hand-written companion. The second
file imports the checker at a pinned revision of
[`lean2zfc`](https://github.com/kmehltretter82/lean2zfc/tree/e46430557aab5bb760c51089ebe24ff74b1d5523).
It does not read the first file. Checking both lets us test the proof while
the automatic translator is still under design.

## Reproduce the local check

Start at the **Brouwser repository root** with Git and a Leap installation
for Lean 4.36.0. The commands below use the `leap` launcher on your path.
The verified setup used Leap 4.36-0.20. Both examples run in a temporary
checkout so your project's toolchain and dependency files stay untouched.

```sh
(
  set -eu
  work=$(mktemp -d)
  git clone --quiet https://github.com/kmehltretter82/lean2zfc.git "$work/prototype"
  git -C "$work/prototype" checkout --quiet --detach e46430557aab5bb760c51089ebe24ff74b1d5523
  cp examples/Transfer.lean examples/TransferIZF.lean "$work/prototype/"
  cd "$work/prototype"
  leap lean Transfer.lean
  leap lean TransferIZF.lean
  printf 'Example checkout kept at %s\n' "$work/prototype"
)
```

Both checks should finish successfully. The companion should report

```text
transferCertificate accepted logic=intuitionistic theory=izf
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

For a negative test in the temporary copy, replace `inB` with `inA` in the
final `.andI inD inB`. Checking the companion should now fail because the
witness lacks the requested proof of membership in $B$.

Changing only the original theorem leaves the hand-written certificate
unchanged. Catching that mismatch automatically is the first source
correspondence milestone in the [plan](../PLAN.md).
