/- Adapted from lean2zfc e464305, Lean2ZFC/IZF/Command.lean.
   Changes: names, axiom report. See docs/UPSTREAM.md. -/
import Brouwser.IZF.Json
import Brouwser.IZF.Report
import Lean.Elab.Command

/-! Checking a named IZF certificate with an explicit target. The term
must supply both a first-order statement and an executable proof tree. -/

namespace Brouwser.IZF
open Lean Elab Command

def certifyNamed (name : String) (t : Theory) (c : Certificate)
    (paths : Option (String × String)) : CommandElabM Unit := do
  match ← certify t c paths with
  | .error e => throwError "{e}"
  | .ok _ =>
    logInfo m!"{name} accepted logic=intuitionistic theory={t.tag}\n{report t c.2}"

syntax (name := izfCertify) "#certify " ident " using " ident (" with " ident)?
  (" to " str str)? : command

macro_rules
  | `(#certify $id:ident using $target:ident $[with $ext:ident]? $[to $out:str $goal:str]?) => do
    unless target.getId == `izf do Macro.throwErrorAt target "expected izf"
    let theory ← match ext with
      | none => `(Theory.izf)
      | some e =>
        unless e.getId == `brouwer do Macro.throwErrorAt e "expected brouwer"
        `(Theory.izfBrouwer)
    let paths ← match out, goal with
      | some c, some s => `(some ($c, $s))
      | _, _ => `(none)
    `(run_cmd certifyNamed $(quote id.getId.toString) $theory $id $paths)

end Brouwser.IZF
