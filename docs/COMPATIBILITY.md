# Lean 4 compatibility and proof checking

## What users should be able to keep

Our intended interface is a [Lake package](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
with an optional command module. Keep ordinary definitions and proofs in
their existing `.lean` files. A separate file imports the user's module and
Brouwser, then selects the declarations to certify. A collaborator can still
open and check the original file without Brouwser.

The [consumer test](../tests/consumer/Certify.lean) selects the original
declaration by name and translates it within the [supported fragment](TRANSLATION.md).
The [companion example](../examples/README.md) also checks an independently
written certificate against the derived statement. There is no tagged
release or standalone executable yet.

| Component | Role | What it can establish |
| --- | --- | --- |
| Standard Lean 4 toolchain and Lake | Intended user workflow | The original source works in a particular Lean environment. |
| [Leap](https://github.com/zksecurity/leap) | Alternative toolchain for development and compatibility testing | The source passes that specific Leap build. |
| Source translator | Read a supported theorem type and optionally its proof term | The proposed interpretation is visible for review. Unsupported dependencies stop translation. |
| IZF checker | Replay the proof under the selected theory | The exact supplied target has a derivation in the encoded calculus. |
| Independent checker, planned | Replay the same certificate without either host toolchain | The result can be checked separately from the producer. |

## Version targets

The first target follows the default listed in the [Prove2Me FAQ](https://prove2.me/faq)
on 1 January 2027. The platform also supports older environments. A particular
theorem's own environment takes precedence over the default. The
[Prove2Me environment reference](https://github.com/prove2me/prove2me_workspace/blob/main/references/prove.md)
lists the matching toolchain and Mathlib revisions.

| Purpose | Revision | Evidence |
| --- | --- | --- |
| Lean 4 source compatibility | [v4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) | Target for a clean consumer test |
| Mathlib integration | [`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) | Target when an example needs Mathlib |
| Leap for 4.33.1 | [`lean-4.33` port](https://github.com/kmehltretter82/leap/tree/lean-4.33) | Experimental. Require an exact tested revision and matching core artifacts before claiming support. |
| Current package | [Leap 4.36-0.20](https://github.com/zksecurity/leap/releases/tag/4.36-0.20) and the calculus of [`lean2zfc` at e464305](https://github.com/kmehltretter82/lean2zfc/tree/e46430557aab5bb760c51089ebe24ff74b1d5523) | Package, tests, both example files and a separate consumer project checked locally targeting Lean 4.36.0 |

The branch name alone does not establish version support. In the initial
port investigation the similarly named `lean-4.33.1` branch pointed at a
4.36 release commit. Check the target revision, runtime, artifact format
and actual example builds together. Keep each version's workspace, manifest
and caches separate. Compare the target formulas and verdicts across tools.
Binary cache interchange is outside the compatibility goal.

### Keep your project's pin

Brouwser currently pins Lean 4.36.0. Lake's `lake update` raises a project's
`lean-toolchain` to the newest version among its dependencies, so adding
Brouwser to a project on 4.33.1 would change the project's pin. Run
`lake update --keep-toolchain` to prevent this. This follows from
[Lake's source](https://github.com/leanprover/lean4/blob/v4.33.1/src/lake/Lake/Load/Resolve.lean)
and has not been tried here. Whether Brouwser then builds on 4.33.1 is
the question for [milestone 5](../PLAN.md#5-establish-lean-4-compatibility).

## Do we need two forks?

A user should be able to choose either toolchain. The existing Leap fork
is the place for changes needed to support the older Lean environment.
Brouwser can be developed as a separate library without maintaining a second
fork of the upstream Lean 4 compiler.

Leap supplies its own parser, elaborator, kernel and build tools. A working
Leap distribution still needs matching Lean core and LeapMeta artifacts.
Building a toolchain from source can require bootstrap inputs beyond what
a user needs to build a project. See the [Leap distribution layout](https://github.com/zksecurity/leap/blob/c9aeede5ffbbd620d0ccdb1fea21786965770370/release/build.sh)
and its [compatibility policy](https://github.com/zksecurity/leap/blob/main/POLICIES.md).

Keep any new toolchain integration optional. In particular, preserve the
host's logical rules. WC-N is a schema in the object theory that Brouwser
checks. Adding it to the host as a global axiom would conflict with the
host's available classical reasoning.

## What should a verifier trust?

A fast build tells us little about the mathematical meaning of an exported
statement. Three checks address different failure modes.

1. **Check the source.** Keep the exact toolchain and dependencies. Reject
   errors, unresolved proof obligations and unapproved axioms. Record
   timeouts separately. Prove2Me decides acceptance on its own server.
2. **Check the interpretation.** Review the first-order formula against the
   original statement and its definitions. A translator could drop a premise,
   change a quantifier or choose the wrong representation. Even a perfect
   proof checker can accept a proof of the wrong formula.
3. **Check the derivation.** Supply the expected statement independently of
   the proof and select IZF or IZF with WC-N explicitly. Verify each rule
   and require a closed result. Reject an unauthorized rule even if the
   certificate header has been rewritten.

Leap documents a [machine-checked soundness argument](https://github.com/zksecurity/leap/blob/main/kernel/verification/README.md)
for its typed kernel interface under [stated assumptions](https://github.com/zksecurity/leap/blob/main/kernel/verification/ASSUMPTIONS.md).
Its scope excludes the elaborator, error recovery and the correspondence
between the verified source and a distributed binary. A local port needs
its own evidence about which code and assumptions carry over.

The [prototype's soundness theorem](https://github.com/kmehltretter82/lean2zfc/blob/e46430557aab5bb760c51089ebe24ff74b1d5523/Lean2ZFC/IZF/Sound.lean)
has a different subject. It proves preservation of truth in constant-domain
Kripke models satisfying all instances of the selected axioms. Model
existence, the intended meaning of the encoding, file parsing and correctness
of source translation remain separate questions.

### Why fixed equality matters

[Reflection.lean](../BrouwserTests/Reflection.lean) proves a limitation of
this particular semantics. At a starting world choose a singleton A, and
use Separation to form B containing just the elements of A satisfying a
fixed proposition P. If P holds at a later world, it persists from there.
Extensionality then gives B = A. Equality is identity on the common domain,
so the original singleton element was already in B at the starting world.
Thus P already held there.

The theorem `reflectSat` needs no classical premise. With excluded middle
explicitly assumed in the metatheory, `semanticEM` shows that every model
of either set theory in this semantics validates every instance of excluded
middle. This limits the usefulness of the model hypothesis, particularly
for [WC-N and its conflict with classical reasoning](https://plato.stanford.edu/entries/intuitionism/).
The argument proves neither an object-level derivation of excluded middle
nor an inconsistency in the calculus. The guarantee `check_derives` needs
no model.

## Foundations

The prototype uses the [Collection presentation of IZF](https://plato.stanford.edu/entries/set-theory-constructive/axioms-CZF-IZF.html).
It treats conjunction, disjunction and existential quantification directly.
For instance, refuting the claim that a set has no members does not in
general supply a member.

The optional extension follows [weak continuity for numbers, §3.5](https://plato.stanford.edu/entries/intuitionism/).
For any total relation from sequences of natural numbers to natural numbers,
each input has a finite prefix on which one answer works for every matching
sequence. The bound can depend on the input. This adds neither the full
continuous choice principle nor the fan theorem.
