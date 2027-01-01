# Repository Guidelines

## Project Structure

`import Brouwser` exposes the logical core of the intuitionistic set theory
(IZF) checker. Keep JSON, reporting, `#certify`, and CLI support in separate
modules under `Brouwser/IZF/`. Maintain `Report.lean`, `Command.lean`, and
`Cli.lean` here.

Change files marked “Copied from lean2zfc” upstream, then sync them with
`scripts/upstream.py` as described in [docs/UPSTREAM.md](docs/UPSTREAM.md).
Preserve the `lean2zfc.izf.v1` certificate format.

## Build and Development

Use Leap exclusively for local Lean work, including dependency builds,
diagnostics, and verification. The local launcher is `~/.local/bin/leap`
for Lean 4.36.0. Never invoke Lake, stock Lean, or scripts that fall back
to either. Preserve manifests and toolchain pins. For version mismatches,
use a separate Leap-compatible copy, document differences, and report
unresolved blockers. Prove2Me handles server verification.

Run these commands from the repository root.

- `leap build --wfail` builds the library and Lean tests and fails on warnings.
- `leap lean examples/TransferIZF.lean` checks the witness certificate.
- `python3 tests/test_package.py` runs the Python 3 integration suite, including
  the CLI, examples, and standalone project in `tests/consumer/`.

## Coding Style

Indent Lean by two spaces. Use PascalCase for modules and types, lowerCamelCase
for definitions such as `axiomNodes`, and snake_case for theorems such as
`kind_represents`. Declare parameters explicitly because `autoImplicit` is off.
Use four spaces and snake_case for Python functions.

## Testing

Add Lean tests under `BrouwserTests/` and import new modules in
`BrouwserTests.lean`. Use `#guard_msgs` for diagnostics. Name Python
`unittest` methods `test_*`. Run a single case with
`python3 tests/test_package.py Cli.test_formats`. Pair certificates in
`tests/fixtures/` with matching `.stmt.json` files.

Follow `examples/Transfer.lean` and `examples/TransferIZF.lean` for new examples.
Keep the source independent of Brouwser. State the required theory and test
one change that must cause rejection. Verify by hand that the target formula
matches the source theorem.

## Commits and Pull Requests

Use a short imperative subject such as “Package the IZF checker as a Lean 4
library”. Explain the intended effect, checks run, and remaining review steps
in the pull request. For adapted code, record the origin and revision, retain
license notices, and mark modified files. See [CONTRIBUTING.md](CONTRIBUTING.md).
