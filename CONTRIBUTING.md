# Contributing to Brouwser

Start with the [witness example](examples/README.md) and the
[development plan](PLAN.md). Small examples with an independently written
mathematical statement are especially useful at this stage.

## Propose an example

1. Write a short `.lean` file with as few imports as possible. Keep the
   mathematical theorem usable without Brouwser.
2. State the target formula in ordinary mathematical notation. Explain how
   each source type, parameter and hypothesis is represented.
3. Name the theory you expect to need. If the example uses Brouwer's weak
   continuity principle, identify the step that uses it.
4. Include one change that should cause rejection. A missing domain bound,
   an escaping witness or a proof using a stronger theory makes a good test.

Report what has been checked and what still rests on human review. Keep
experiments with new axioms in an explicitly selected target theory.

## Report a compatibility problem

Include the smallest public source example you can share, the exact
toolchain and dependency revisions, the platform, the command and the
observed diagnostic. Indicate which stage failed. A timeout, an elaboration
error, an unsupported translation and a rejected certificate call for
different fixes.

Use a separate checkout when trying another toolchain version. Preserve
the original project's pins. Omit private problems, credentials, local
caches and generated build directories from reports and pull requests.

## Submit a change

Describe the intended effect and the checks you ran. These commands build
the package with its Lean tests, then test the command line, the examples
and a separate consumer project. They need Python 3 and a Leap installation
for Lean 4.36.0.

```sh
leap build --wfail
python3 tests/test_package.py
```

The calculus is copied from lean2zfc. Changes to it
[start there](docs/UPSTREAM.md#one-maintained-copy). When adapting code
from another project, include its origin and revision, retain applicable
license and attribution notices, and mark changes to imported files.
Brouwser uses the [Apache License 2.0](LICENSE).
