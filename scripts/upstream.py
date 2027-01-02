#!/usr/bin/env python3
"""Keep the copied calculus identical to its source in lean2zfc.

    python3 scripts/upstream.py ../lean2zfc              compare with the pinned revision
    python3 scripts/upstream.py ../lean2zfc --rev HEAD   look for changes made since
    python3 scripts/upstream.py ../lean2zfc --write      copy the pinned revision again

The argument is a local Git checkout of lean2zfc. Its working tree is never
read. Every difference from upstream in a copied file is declared below.
To move to another revision, edit PIN, run --write and then run the tests.
"""

import argparse
import difflib
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PIN = "3ec69b875cdcce9c2a241bed0517260beb41c82f"

# The logical core. These modules import nothing but each other.
CORE = {
    "Lean2ZFC/Basic.lean": "Brouwser/Basic.lean",
    "Lean2ZFC/IZF.lean": "Brouwser/IZF.lean",
    "Lean2ZFC/IZF/Syntax.lean": "Brouwser/IZF/Syntax.lean",
    "Lean2ZFC/IZF/Brouwer.lean": "Brouwser/IZF/Brouwer.lean",
    "Lean2ZFC/IZF/Axioms.lean": "Brouwser/IZF/Axioms.lean",
    "Lean2ZFC/IZF/Deduction.lean": "Brouwser/IZF/Deduction.lean",
    "Lean2ZFC/IZF/Check.lean": "Brouwser/IZF/Check.lean",
    "Lean2ZFC/IZF/Sound.lean": "Brouwser/IZF/Sound.lean",
}
COPIED = CORE | {
    "Lean2ZFC/Output.lean": "Brouwser/Output.lean",
    "Lean2ZFC/IZF/Json.lean": "Brouwser/IZF/Json.lean",
    "Lean2ZFC/IZF/Examples.lean": "Brouwser/IZF/Examples.lean",
    "Lean2ZFCTests/IZF.lean": "BrouwserTests/IZF.lean",
}
# Maintained here. Upstream changes are reported so that someone can look at them.
ADAPTED = {
    "Lean2ZFC/IZF/Command.lean": "Brouwser/IZF/Command.lean",
    "Lean2ZFC/IZF/Cli.lean": "Brouwser/IZF/Cli.lean",
}
# Applied before renaming. Each old text must occur exactly once.
EDITS = {
    "Lean2ZFC/Basic.lean": [
        ("# Shared helpers\n\nDe Bruijn renaming utilities used by both `PureZFC` and `ZLeanCore`.\n",
         "De Bruijn renaming under a binder.\n"),
        ("/-- Boolean guard for `Option` computations. -/\n"
         "def req (b : Bool) : Option Unit := if b then some () else none\n\n", ""),
    ],
}


def show(repo, rev, path):
    r = subprocess.run(["git", "-C", str(repo), "show", f"{rev}:{path}"],
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"cannot read {path} at {rev}: {r.stderr.strip()}")
    return r.stdout


def translate(path, text):
    changes = "names"
    for old, new in EDITS.get(path, []):
        if text.count(old) != 1:
            sys.exit(f"{path}: a declared edit no longer applies, review EDITS")
        text = text.replace(old, new)
        changes = "names, unused helper removed"
    # Case matters. The certificate format keeps its name lean2zfc.izf.v1.
    text = text.replace("Lean2ZFC", "Brouwser")
    return (f"/- Copied from lean2zfc {PIN[:7]}, {path}. Changes: {changes}.\n"
            f"   Do not edit. See docs/UPSTREAM.md. -/\n{text}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("checkout", type=pathlib.Path)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--rev", default=PIN, help="compare with this revision instead of the pin")
    mode.add_argument("--write", action="store_true", help="overwrite the copied files")
    args = ap.parse_args()

    differs = False
    for src, dst in COPIED.items():
        want = translate(src, show(args.checkout, args.rev, src))
        path = ROOT / dst
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(want)
            continue
        have = path.read_text() if path.exists() else ""
        if have != want:
            differs = True
            sys.stdout.writelines(difflib.unified_diff(
                have.splitlines(True), want.splitlines(True), dst, f"{src} at {args.rev}"))
    for src, dst in ADAPTED.items():
        if show(args.checkout, args.rev, src) != show(args.checkout, PIN, src):
            differs = True
            print(f"{src} changed upstream since {PIN[:7]}. Review {dst}.")
    if args.write:
        print(f"wrote {len(COPIED)} files from {PIN[:7]}")
    elif differs:
        sys.exit(1)
    else:
        print(f"{len(COPIED)} copied files match lean2zfc at {args.rev}")


if __name__ == "__main__":
    main()
