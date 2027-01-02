# Brouwser development plan

The first release should let a mathematician add one dependency to a Lean 4
project, select a theorem and review the exact IZF statement and proof.
Aim for ten ordinary Lean theorems with automatically produced certificates,
including examples that use set axioms. Start with one complete example.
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
- [x] Connect the example's two files. Reject the old certificate when the
  source conclusion changes from Q to P.
- [x] Translate the proof of `transfer` directly and compare its exported
  certificate with the hand-written one.
- [x] Translate a theorem whose certificate uses Separation
  ([Complement.lean](examples/Complement.lean),
  [ComplementIZF.lean](examples/ComplementIZF.lean)).
- [x] Replay a source-derived certificate without either host toolchain
  ([replay.py](scripts/replay.py), [format specification](docs/FORMAT.md)).

The [compatibility plan](docs/COMPATIBILITY.md) separates the package,
the toolchain and the proof checker. The milestones below describe the
work in priority order.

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
[compared byte for byte](docs/UPSTREAM.md) on request. Automate this
comparison until Brouwser can maintain the calculus and lean2zfc can
depend on it. Track other versions in milestone 5.

## 2. Derive a statement from source

Work on the tested Leap 4.36.0 setup while broader compatibility is open.
Begin with `transfer`. Read the elaborated theorem type separately from its
proof. Support one carrier parameter, unary predicates, implication, universal
and existential quantification and conjunction. Translate the carrier to a set
and restrict its element quantifiers explicitly. Preserve all assumptions.

- Print the derived target in readable mathematical notation and in a
  canonical machine-readable form. Expose the mapping of variables.
- Compare it with the independently written `transferGoal`. Renaming a bound
  variable should preserve the target. Swapping the predicates, dropping a
  premise, changing the conclusion from Q to P or losing a domain restriction
  must fail the comparison, even if the revised source still proves a theorem.
- Allow empty carriers. No rule may silently add an inhabitant to a source type.
- Reject unsupported declarations with the offending source location and
  dependency. Keep the original file usable in Lean.

**Done when** the companion can replay the hand-written proof against the
source-derived statement and all the mismatch tests fail as expected.

**Status.** [The statement pass](Brouwser/IZF/Source.lean) handles this
fragment. [Lean tests](BrouwserTests/Source.lean) check binder renaming,
predicate order and premise preservation. [Integration tests](tests/test_package.py)
exercise the command, including a changed conclusion and a missing bound.
The interpretation remains subject to review.

## 3. Produce the proof

Translate the proof of `transfer` first. Handle local assumptions, implication
and quantifier rules, witness introduction and existential elimination.
Add equality transport and disjunction with focused regression tests.
Support a companion module that selects declarations by name.

- Reject unresolved metavariables, placeholders, unexpected axioms and
  classical proof steps that lack a supported constructive translation.
- Distinguish direct translation from a newly constructed proof of the same
  target. Record which method produced each proof.
- Report the axioms used by this derivation. A different proof could use
  fewer axioms. Give schema parameters readable names in reports and make
  the full indexed terms available for inspection.
- Use the prototype's `outside` and `finiteInput` certificates to test plain
  IZF and the optional extension. Leave the extension disabled unless selected.

**Done when** the unchanged source theorem yields a replayable certificate
without a hand-written proof tree. A failure to translate must never be
reported as evidence that the theorem has no constructive proof.

**Status.** [Direct translation](docs/TRANSLATION.md) handles `transfer`,
`complement`, and variations using falsity, negation, disjunction,
biconditionals, carrier equality transport (`Eq.refl`, `Eq.subst`, `Eq.rec`,
`Eq.ndrec`, `Eq.symm`, `Eq.trans`), bounded predicate quantifiers and
definable subset witnesses via Separation. The exported `transfer` example
matches the hand-written certificate byte for byte, and `complement` produces
a Separation derivation rejected under pure logic. [SetWitness.lean](Brouwser/IZF/SetWitness.lean)
also uses Pairing for a singleton and Collection followed by Separation
for the image of an endofunction. The two checkers print named schema
arguments alongside their full indexed formulas. The command distinguishes
direct translation, goal-directed construction for Empty and Unit, and
supplied proofs.

## 4. Deliver independent replay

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

**Status.** [`docs/FORMAT.md`](docs/FORMAT.md) documents `lean2zfc.izf.v1`
and its trust boundaries. [`scripts/replay.py`](scripts/replay.py) implements
an independent Python 3 checker using only the standard library, enforcing
byte-size limits, iterative nesting-depth checks, duplicate-key rejection,
strict schema decoding and full derivation checking without calling Lean or
Leap. [The integration suite](tests/test_package.py) cross-checks all five
upstream fixtures, all ten automatic examples and damaged proofs. The
[shared IZF writer](Brouwser/IZF/Json.lean) checks both output paths before
opening either file, including directory aliases, possible hard links and
dangling symlinks. The [upstream change](docs/UPSTREAM.md) is included in
lean2zfc revision `3ec69b8` on `faster-builder`.

## 5. Establish Lean 4 compatibility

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

**Status.** The clean consumer and fixture checks pass under Leap targeting
both 4.36.0 and 4.33.1. The [4.33.1 experiment](docs/COMPATIBILITY.md#local-leap-comparison)
uses a separate copy. Standard Lean and Lake validation and any Prove2Me
server result remain open.

## 6. Grow the mathematical library

Build small examples that force a design decision before adding a general
translation rule. Start these examples alongside milestones 2 and 3.
After witness transfer, [Complement.lean](examples/Complement.lean) and
[ComplementIZF.lean](examples/ComplementIZF.lean) represent a predicate
complement on D by a subset of D using Separation, and confirm that pure
logic rejects the same proof.

| Example | What it tests | Status |
| --- | --- | --- |
| Relative complement | Separation with an explicit carrier bound | Checked (`Complement.lean`) |
| Singleton and image of a function | Pairing, Collection and Separation | Checked for [singletons](examples/Singleton.lean) and [endomap images](examples/Image.lean) |
| Empty and unit types | Existence, uniqueness and elimination without hidden inhabitants | Checked by [proof construction](examples/EmptyUnit.lean) |
| Ordered pairs and function graphs | Totality, single-valuedness and application | [Checked](examples/Graphs.lean) for endomaps with a graph premise. Building arbitrary graphs remains open. |
| Natural numbers and induction | The least inductive set, recursion and witness construction | Planned |
| Lists over an arbitrary set | Append with the empty list, associativity and reversal | Planned |
| Finite indexed families | Explicit bounds and transport in dependent types | Planned |
| Continuity on sequences | Dependence on the explicitly selected WC-N extension | Planned |

For each addition, include a readable target, a positive proof, a nearby
invalid proof and a measurement of certificate size and replay time. Review
the interpretation of the source type separately from checker correctness.

## Parallel research on semantics

The original semantics interpreted equality as fixed identity. With Pairing,
Separation and Extensionality, any formula true at an accessible future
world already holds at the starting world. Under classical
reasoning about these models, every instance of excluded middle is valid.
The original growing-membership example tested pure logic only.

- [Reflection.lean](BrouwserTests/Reflection.lean) proves this limitation.
  [The implications for WC-N](docs/COMPATIBILITY.md#why-fixed-equality-matters)
  concern `check_sound` and its model hypothesis. The syntactic guarantee
  `check_derives` stands separately.
- [Growing equality](Brouwser/IZF/Sound.lean) now has persistence,
  substitution and checker soundness. The [two-world interpretation](docs/SEMANTICS.md)
  validates plain IZF given a metatheoretic selection premise for Collection.
  At the root it refutes universally decidable equality. The non-derivability
  theorem takes that premise explicitly.
- Find a nonclassical model for the optional WC-N extension. A realizability
  interpretation is a separate open direction.

## Release boundaries

The initial scope excludes arbitrary Mathlib translation, unrestricted
universe polymorphism and any claim that a toolchain's consistency proof
establishes IZF consistency. Future compiler changes need a concrete example
that cannot be handled by the package interface and a way to keep existing
Lean 4 users working.
