# Brouwser development plan

The first release should let a mathematician add one dependency to a Lean 4
project, select a theorem and review the exact IZF statement and proof.
A second person should be able to replay the result without the original
project, tactics, AI agent or build cache.

## Starting point

- [x] Write a [plain Lean theorem](examples/Transfer.lean) and a
  [hand-written target certificate](examples/TransferIZF.lean) for the same
  mathematical argument. Check both.
- [x] In [lean2zfc at e464305](https://github.com/kmehltretter82/lean2zfc/tree/e46430557aab5bb760c51089ebe24ff74b1d5523/Lean2ZFC/IZF),
  check first-order derivations under explicit theories and prove conditional
  soundness for constant-domain Kripke semantics.
- [x] Package that checker as a Lean 4 library. Check both modes from a
  [separate consumer project](tests/consumer/Certify.lean), using Leap for
  Lean 4.36.0.
- [ ] Connect the example's two files so changing the Lean statement
  invalidates any certificate for the old statement.

The [compatibility plan](docs/COMPATIBILITY.md) separates the package,
the toolchain and the proof checker. The milestones below are proposed work.
The checkboxes above describe only what exists today.

## 1. Package the checker

Start with the prototype's formula, deduction, axiom, checking and soundness
modules plus their binder helper. Keep JSON, file handling, commands and
editor integration outside the logical core. Record the upstream revision,
preserve attribution and identify modified files. Arrange for one maintained
copy of the calculus so the two projects cannot silently diverge.

- Expose the checker as an ordinary Lean 4 library available through Lake.
  Use a separate import for commands. Keep Mathlib optional for the core.
- Preserve the five prototype examples and their negative tests. Retain the
  existing certificate format for the first interoperability tests.
- Keep IZF as the default. Enable WC-N only on an explicit request. Report
  permitted axioms separately from the axiom instances the proof actually uses.

**Done when** a fresh consumer project imports the package and checks both
modes. A plain IZF run must reject the WC-N proof even after its header is
edited. The consumer must keep its original theorem file and toolchain pin.

**Status.** [The package tests](tests/test_package.py) meet these conditions
with Leap on Lean 4.36.0. The calculus is still maintained in lean2zfc and
[compared byte for byte](docs/UPSTREAM.md) on request. Deciding which
repository keeps the only copy remains open. Consumers on other versions
belong to milestone 2.

## 2. Establish Lean 4 compatibility

Target the [Prove2Me environment](docs/COMPATIBILITY.md#version-targets)
first. Use a separate workspace for the existing 4.36.0 prototype. Run the
same source examples across the supported environments. Keep version-specific
metaprogramming code in a small adapter.

- Check the example with the standard Lean 4 and Lake distribution in a
  clean consumer environment before advertising support for it.
- Run the same fixtures through the matching Leap port. Compare statements,
  policy decisions and replay results. Record timeouts separately.
- Keep the Leap port in its own repository. A Brouwser user should never
  need to maintain a compiler fork to open an ordinary theorem file.

**Done when** both toolchains pass the consumer test for the same documented
version. Record the exact toolchain, Mathlib revision when used, platform and
results. A Prove2Me compatibility claim also needs a server result for the
plain source in the selected environment.

## 3. Derive a statement from source

Begin with `transfer`. Read the elaborated theorem type separately from its
proof. Support one carrier parameter, unary predicates, implication, universal
and existential quantification and conjunction. Translate the carrier to a set
and restrict its element quantifiers explicitly. Preserve all assumptions.

- Print the derived target in readable mathematical notation and in a
  canonical machine-readable form. Expose the mapping of variables.
- Compare it with the independently written `transferGoal`. Renaming a bound
  variable should preserve the target. Swapping the predicates, dropping a
  premise or losing a domain restriction must fail the comparison.
- Allow empty carriers. No rule may silently add an inhabitant to a source type.
- Reject unsupported declarations with the offending source location and
  dependency. Keep the original file usable in Lean.

**Done when** the companion can replay the hand-written proof against the
source-derived statement and all the mismatch tests fail as expected.

## 4. Produce the proof

Translate the proof of `transfer` first. Handle local assumptions, implication
and quantifier rules, witness introduction and existential elimination.
Add equality transport and disjunction with focused regression tests.
Support a companion module that selects declarations by name.

- Reject unresolved metavariables, placeholders, unexpected axioms and
  classical proof steps that lack a supported constructive translation.
- Distinguish direct translation from a newly constructed proof of the same
  target. Record which method produced each proof.
- Use the prototype's `outside` and `finiteInput` certificates to test plain
  IZF and the optional extension. Leave the extension disabled unless selected.

**Done when** the unchanged source theorem yields a replayable certificate
without a hand-written proof tree. A failure to translate must never be
reported as evidence that the theorem has no constructive proof.

## 5. Deliver independent replay

Specify a versioned format and implement a small second checker that does
not call Lean, Leap or the certificate generator. Accept the expected
statement and the allowed theory from the verifier. Validate binder scope,
hypotheses, schema expansion and the exact closed conclusion.

Treat files as untrusted. Test malformed inputs, duplicate fields, excessive
nesting, size limits, altered statements and relabeled theories. Cross-check
valid fixtures and deliberately damaged proofs against the reference checker.

**Done when** a clean machine can verify the exported example from the
certificate, a separately supplied statement and the selected policy alone.
Publish the test corpus, known limitations and the evidence for each check.

## 6. Grow the mathematical library

Build small examples that force a design decision before adding a general
translation rule.

| Example | What it tests |
| --- | --- |
| Empty and unit types | Existence, uniqueness and elimination without hidden inhabitants |
| Ordered pairs and function graphs | Totality, single-valuedness and application |
| Natural numbers and induction | The least inductive set, recursion and witness construction |
| Lists over an arbitrary set | Append with the empty list, associativity and reversal |
| Finite indexed families | Explicit bounds and transport in dependent types |

For each addition, include a readable target, a positive proof, a nearby
invalid proof and a measurement of certificate size and replay time. Review
the interpretation of the source type separately from checker correctness.

## Release boundaries

The initial scope excludes arbitrary Mathlib translation, unrestricted
universe polymorphism and any claim that a toolchain's consistency proof
establishes IZF consistency. Future compiler changes need a concrete example
that cannot be handled by the package interface and a way to keep existing
Lean 4 users working.
