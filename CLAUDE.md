# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What exists today

Brouwser aims to certify Lean 4 theorems by producing proofs in intuitionistic Zermelo–Fraenkel set theory (IZF). This repository currently holds only design documents and one worked example. It has no lakefile, `lean-toolchain`, test suite or CI, so nothing builds from the root. The working checker lives in a separate repository, [`lean2zfc`](https://github.com/kmehltretter82/lean2zfc), pinned here at `e46430557aab5bb760c51089ebe24ff74b1d5523`. The translator, the package and the independent checker are all planned work (`PLAN.md`).

## Commands

Use Leap for all local Lean work (`leap build`, `leap lean`). Do not run `lake`, `lean` or `elan` toolchains. The local `leap` launcher targets Lean 4.36.0 only. It refuses to run without an enclosing directory containing a lakefile and a `lean-toolchain` pinned to v4.36.0, and it changes to that directory first, so pass file paths relative to it.

The examples are therefore checked inside a disposable checkout of the prototype. `examples/README.md` has the version that clones from GitHub. With a sibling `../lean2zfc` checkout this works offline, from the root of this repository:

```sh
work=$(mktemp -d)/prototype
git clone --quiet --shared --no-checkout ../lean2zfc "$work"
git -C "$work" checkout --quiet --detach e46430557aab5bb760c51089ebe24ff74b1d5523
cp examples/*.lean "$work/"
cd "$work"
leap lean Transfer.lean       # silent on success
leap lean TransferIZF.lean    # transferCertificate accepted logic=intuitionistic theory=izf
```

- Negative test: in the temporary copy, change the final `.andI inD inB` to `.andI inD inA`. The check must fail with `witness does not establish existential body`.
- The prototype's own checker and tests, from the same checkout: `leap build --wfail +Lean2ZFC.IZF +Lean2ZFC.IZF.Cli +Lean2ZFCTests.IZF`
- A single file: `leap lean Lean2ZFCTests/IZF.lean`

## How the pieces fit

`examples/Transfer.lean` is an ordinary theorem with no imports. `examples/TransferIZF.lean` imports `Lean2ZFC.IZF.Command` and gives a hand-written first-order goal and proof tree for the same argument. **Nothing connects the two files.** Changing the theorem does not invalidate the certificate, and a passing check of both says nothing about whether the statements correspond. Closing that gap is milestone 3.

The checker in `lean2zfc` under `Lean2ZFC/IZF/`:

- `Syntax` (formulas) → `Brouwer` (WC-N schema) → `Axioms` (IZF schemas and allowed theories) → `Deduction` (the `Derives` relation) → `Check` (executable checker, `check_derives`) → `Sound` (validity in constant-domain Kripke models).
- `Command` (provides `#certify`), `Json`, `Cli` and `Examples` are optional imports outside that logical core.
- Theories are `.logic`, `.izf` (the default) and `.izfBrouwer` (IZF plus the WC-N continuity schema). The caller selects the theory. A certificate's header never grants permission.

When editing certificates:

- Formula variables are de Bruijn indices with zero innermost. Hypotheses are numbered separately, most recent first.
- The template passed to `.exI` lives under one extra binder, so its outer indices are shifted by one compared with the surrounding context.
- Source types become sets with explicitly bounded quantifiers. Carriers may be empty, and no rule may add an inhabitant silently.

## Constraints on the design

- WC-N is a schema of the object theory. Never add it to Lean as an axiom, where it would conflict with classical reasoning. Plain IZF must reject a WC-N proof even after its header is edited.
- Original theorem files must keep working without Brouwser, and consumer projects keep their own toolchain pins. Certification requests go in a companion module.
- Keep three claims separate in code, docs and reports: the source builds, the formula matches the source, and the derivation checks. A failed translation is never evidence that no constructive proof exists.
- Two Lean versions are in play. 4.33.1 is the first compatibility target and is not yet validated. 4.36.0 is what the examples were checked with. Use separate workspaces and never edit pins to make a check pass. Milestone 2 also needs evidence from standard Lean and Lake, which the Leap-only rule does not allow you to produce locally, so leave it open.

## Editing the documents

- The prose distinguishes what exists from what is planned. Checkboxes in `PLAN.md` record only what exists. Update the status wording in `README.md`, `PLAN.md` and `docs/COMPATIBILITY.md` together when that changes.
- The pinned `lean2zfc` revision appears in `README.md`, `PLAN.md`, `docs/COMPATIBILITY.md`, `examples/README.md` and this file. Change it everywhere at once, after replaying the examples against the new revision.
- New examples follow `CONTRIBUTING.md`: minimal imports, an independently written target formula, the theory needed, and one change that must cause rejection. Code adapted from elsewhere needs its origin, revision and notices, with modified files marked.
