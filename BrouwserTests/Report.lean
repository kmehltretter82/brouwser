import Brouwser.IZF.Command
import Brouwser.IZF.Examples
import Lean.Util.CollectAxioms

namespace Brouwser.IZF.Tests
open Examples

private def expect (what : String) (found wanted : List String) : Except String Unit := do
  unless found == wanted do throw s!"{what}: expected {wanted}, got {found}"

private def usage : Except String Unit := do
  for (name, _, d) in certificates do
    let some wanted := [("singleton", ["Pairing"]), ("irreflexive", ["Set Induction"]),
        ("collectSingletons", ["Collection", "Pairing"]),
        ("outside", ["Separation"])].lookup name
      | throw s!"state the axioms expected for {name}"
    expect name (d.axioms.map Axiom.label) wanted
  expect "finiteInput" (finiteInputProof.axioms.map Axiom.label) ["WC-N"]
  -- Repeated instances are listed once. Different instances of a schema stay apart.
  let sep := fun p => Proof.ax (.separation p)
  expect "instances" ((Proof.orE (sep .bot) (.andI (sep (.mem 0 0)) (sep .bot))
    (.exE .bot (.ax .empty) (.eqSubst .bot (.ax .union) (.ax .empty)))).axioms.map Axiom.text)
    ["Separation for ⊥ [⊥]", "Separation for z ∈ z [#0 ∈ #0]", "Empty Set", "Union"]
  expect "scopes"
    [(.collection (.all (.ex (.conj (.eq 2 3) (.mem 1 4)))) : Axiom).text,
     (.setInduction (.mem 0 1) : Axiom).text,
     (.weakContinuity (.conj (.mem 0 2) (.eq 1 3)) : Axiom).text]
    ["Collection for ∀ u0, (∃ u1, (y = x ∧ u0 ∈ A)) [∀ (∃ (#2 = #3 ∧ #1 ∈ #4))]",
     "Set Induction for x ∈ param0 [#0 ∈ #1]",
     "WC-N for n ∈ ω ∧ a = param0 [#0 ∈ #2 ∧ #1 = #3]"]
  unless (Axiom.kinds.map Axiom.label).eraseDups.length == Axiom.kinds.length do
    throw "two axioms share a label"
  -- Only the caller's choice of theory changes what is permitted.
  expect "logic" Theory.logic.permitted []
  expect "brouwer" Theory.izfBrouwer.permitted (Theory.izf.permitted ++ ["WC-N"])
  let nested := Formula.all (.imp (.ex (.disj (.mem 0 1) .bot)) (.conj (.eq 0 1) (.all .bot)))
  expect "text" [nested.text] ["∀ ((∃ (#0 ∈ #1 ∨ ⊥)) → (#0 = #1 ∧ (∀ ⊥)))"]

#eval IO.ofExcept usage

/- Permission and use are printed separately. This proof is checked with
Brouwer's principle permitted and does not use it. -/
def plain : Certificate := (outside, outsideProof)

/--
info: plain accepted logic=intuitionistic theory=izf
permitted axioms: Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Separation, Collection, Set Induction
axiom instances used:
  Separation for z ∈ z → ⊥ [#0 ∈ #0 → ⊥]
-/
#guard_msgs in
#certify plain using izf

/--
info: plain accepted logic=intuitionistic theory=izf+brouwer
permitted axioms: Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Separation, Collection, Set Induction, WC-N
axiom instances used:
  Separation for z ∈ z → ⊥ [#0 ∈ #0 → ⊥]
-/
#guard_msgs in
#certify plain using izf with brouwer

run_cmd do
  for a in ← Lean.collectAxioms ``Axiom.kind_represents do
    unless [``propext, ``Quot.sound].contains a do throwError "unexpected axiom {a}"

end Brouwser.IZF.Tests
