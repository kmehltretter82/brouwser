import Brouwser.IZF.ProofTerm
import Brouwser.IZF.Concrete
import Brouwser.IZF.Command
import Lean.Util.CollectAxioms

/-! Inspect a theorem statement or replay a supplied, constructed or directly
    translated proof against it. Both automatic modes audit Lean dependencies. -/

namespace Brouwser.IZF.Source
open Lean Elab Command

private def sourceError {α : Type} (name : Name) (reason : String) : CommandElabM α := do
  let loc := (← findDeclarationRanges? name).map fun r =>
    s!" (line {r.range.pos.line}, column {r.range.pos.column + 1})"
  throwError "{name}{loc.getD ""}: {reason}"

private def readTheorem (name : Name) : CommandElabM (TheoremVal × Statement) := do
  let some (.thmInfo th) := (← getEnv).find? name
    | throwError "{name} is not a theorem"
  match statement th.type with
  | .ok st => return (th, st)
  | .error e => sourceError name s!"statement translation: {e}"

elab "#izf_statement " id:ident : command => withRef id do
  let name ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let (_, st) ← readTheorem name
  logInfo m!"{name}\n{st.describe}\n{(toJson st.goal).compress}"

def replay (name : Name) (t : Theory) (supplied : Option Certificate)
    (paths : Option (String × String)) : CommandElabM Unit := do
  let (th, st) ← readTheorem name
  let (method, d) ← match supplied with
    | some (p, d) => do
      unless st.goal == p do
        throwError "{name}: certificate statement differs from source\n{st.describe}"
      pure ("supplied proof", d)
    | none => do
      if th.value.hasMVar || th.value.hasFVar then
        sourceError name "proof contains unresolved variables"
      for a in ← Lean.collectAxioms name do
        sourceError name s!"proof depends on axiom {a}"
      if let some result := st.construct? then
        match result with
        | .error e => sourceError name s!"proof construction: {e}"
        | .ok d => pure ("constructed proof", d)
      else
        match proofTerm [] th.value with
        | .error e => sourceError name s!"proof translation: {e}"
        | .ok d => pure ("direct translation", d)
  logInfo m!"{name} ({method})\n{st.describe}"
  certifyNamed name.toString t (st.goal, d) paths

syntax (name := certifyTheorem) "#certify_theorem " ident " using " ident
  (" with " ident)? (" from " ident)? (" to " str str)? : command

macro_rules
  | `(#certify_theorem $id:ident using $target:ident $[with $ext:ident]? $[from $c:ident]?
      $[to $out:str $goal:str]?) => do
    let (theory, paths) ← certificateOptions target ext out goal
    let supplied ← match c with
      | some cert => `(some $cert)
      | none => `(none)
    `(run_cmd replay ``$id $theory $supplied $paths)

end Brouwser.IZF.Source
