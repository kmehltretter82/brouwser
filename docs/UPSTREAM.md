# Code from lean2zfc

The checker comes from [`lean2zfc`](https://github.com/kmehltretter82/lean2zfc/tree/3ec69b875cdcce9c2a241bed0517260beb41c82f)
at revision `3ec69b875cdcce9c2a241bed0517260beb41c82f`. Both projects use the
Apache License 2.0. Each file below carries a notice with its origin.

| Files | Status |
| --- | --- |
| `Brouwser/Basic.lean`, `Brouwser/IZF.lean` and `Syntax`, `Brouwer`, `Axioms`, `Deduction`, `Check`, `Sound` under `Brouwser/IZF/` | Logical core. Copied with `Lean2ZFC` renamed to `Brouwser`. An unused helper was removed from `Basic.lean`. |
| `Brouwser/Output.lean`, `Brouwser/IZF/Json.lean`, `Brouwser/IZF/Examples.lean`, `BrouwserTests/IZF.lean` | Copied with the same renaming. |
| `Brouwser/IZF/Command.lean`, `Brouwser/IZF/Cli.lean` | Adapted and maintained here. They also report axioms. |
| `tests/fixtures/` | Certificates and statements written by the lean2zfc command line at that revision. |
| `tests/test_package.py` | `finite_input_statement` and parts of `Cli` come from `tests/test_validator.py`. |

All other files were written for Brouwser. Certificates keep the format name
`lean2zfc.izf.v1`, so either tool can replay files from the other.

After [the original import](https://github.com/kmehltretter82/lean2zfc/tree/e46430557aab5bb760c51089ebe24ff74b1d5523),
lean2zfc commit `16246db` moved the destination checks to the shared
IZF writer. The subsequent commit `3ec69b8` generalized the checks to
`Output.prepare` across backends and added persistent equality to
`IZF.Sound`. Brouwser retains `certifyFiles` as an alias of `certify`.
The upstream CLI regenerated all five fixture pairs byte for byte.
The [two-world model](SEMANTICS.md) is maintained in Brouwser.

## One maintained copy

The copied files are maintained in lean2zfc for now. Change the calculus
there, then copy it here. [`scripts/upstream.py`](../scripts/upstream.py)
declares every permitted difference and compares the files byte for byte.
It reads a local checkout and needs no network access.

```sh
python3 scripts/upstream.py ../lean2zfc              # the copy matches the pinned revision
python3 scripts/upstream.py ../lean2zfc --rev HEAD   # upstream has not moved on since
```

To adopt a newer revision, change `PIN` in the script, run it with `--write`,
regenerate the fixtures with the lean2zfc command line and run all the tests.
Update the revision in this file and in the notices of the adapted files.

Nobody runs these comparisons automatically yet. Making lean2zfc import this
package would remove the second copy, and remains open.
