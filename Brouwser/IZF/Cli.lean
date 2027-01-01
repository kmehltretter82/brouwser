/- Adapted from lean2zfc e464305, Lean2ZFC/IZF/Cli.lean.
   Changes: names, mode selection, axiom report. See docs/UPSTREAM.md. -/
import Brouwser.IZF.Examples
import Brouwser.IZF.Json
import Brouwser.IZF.Report

/-! File adapter for hand-written certificates. The checker itself needs no IO. -/

namespace Brouwser.IZF.Cli

private def examples : List (String × Certificate) :=
  Examples.certificates ++ [("finiteInput", Examples.finiteInput)]

private def usage : IO UInt32 := do
  IO.eprintln "usage: brouwser izf [with brouwer] (emit NAME CERT STMT | check CERT STMT)"
  IO.eprintln s!"examples: {String.intercalate ", " (examples.map Prod.fst)}"
  IO.eprintln "finiteInput requires with brouwer"
  return 2

private def runWith (t : Theory) : List String → IO UInt32
  | ["emit", name, path, expected] => do
    if path == expected then IO.eprintln "expected two distinct paths"; return 2
    let some c := examples.lookup name
      | IO.eprintln s!"unknown IZF example {name}"; return 2
    match ← certify t c (some (path, expected)) with
    | .error e => IO.eprintln s!"REJECTED: {e}"; return 1
    | .ok _ =>
      IO.println s!"{name} accepted logic=intuitionistic theory={t.tag}\n{report t c.2}"
      return 0
  | ["check", path, expected] => do
    let cert := Lean.Json.parse (← IO.FS.readFile path)
    let stmt := Lean.Json.parse (← IO.FS.readFile expected)
    let result : Except String Proof := do
      let doc ← cert
      discard <| checkDocument t (← readStatement (← stmt)) doc
      doc.getObjValAs? Proof "proof"
    match result with
    | .error e => IO.eprintln s!"REJECTED: {e}"; return 1
    | .ok d =>
      IO.println s!"ACCEPTED logic=intuitionistic theory={t.tag}\n{report t d}"
      return 0
  | _ => usage

/-- The mode comes from the arguments. A certificate cannot select it. -/
def run : List String → IO UInt32
  | "izf" :: "with" :: "brouwer" :: rest => runWith .izfBrouwer rest
  | "izf" :: rest => runWith .izf rest
  | _ => usage

end Brouwser.IZF.Cli
