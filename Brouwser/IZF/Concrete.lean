import Brouwser.IZF.Source
import Brouwser.IZF.Examples

/-! Construct proofs for closed properties of Empty and Unit. This is
    goal-directed proof construction, separate from proof term translation. -/

namespace Brouwser.IZF.Source

/-- Under d bounded variables followed by D and e, each variable comes
    with a membership hypothesis. The next hypothesis defines D = {e}. -/
private def equalPoint (d i : Nat) : Except String Proof := do
  if i == d + 1 then return .eqRefl i
  unless i < d do throw "expected a bounded unit element"
  return .impE (.andL (.allE i (.hyp d))) (.hyp i)

private partial def unitBody (d : Nat) (p : Formula) : Except String Proof := do
  match p with
  | .all (.imp (.mem 0 k) body) =>
    unless k == d + 1 do throw "expected a universal quantifier over Unit"
    return .allI (.impI (.mem 0 k) (← unitBody (d + 1) body))
  | .ex (.conj (.mem 0 k) body) =>
    unless k == d + 1 do throw "expected an existential quantifier over Unit"
    let e := d + 1
    let member := Proof.impE (.andR (.allE e (.hyp d))) (.eqRefl e)
    return .exI (.conj (.mem 0 k) body) e (.andI member (← unitBody d (body.inst e)))
  | .eq i j =>
    let symm := Proof.eqSubst (.eq 0 (j + 1)) (← equalPoint d j) (.eqRefl j)
    return .eqSubst (.eq (i + 1) 0) symm (← equalPoint d i)
  | .conj a b => return .andI (← unitBody d a) (← unitBody d b)
  | _ => throw "expected bounded unit quantifiers, conjunction or equality"

private def concreteProof (body : Formula) : Except String Proof := do
  let .conj repr p := body | throw "missing carrier representation"
  let goal := Formula.ex body
  if repr == .all (.neg (.mem 0 1)) then
    let .all (.imp (.mem 0 1) q) := p | throw "expected a universal quantifier over Empty"
    let elim := Proof.allI (.impI (.mem 0 1)
      (.absurd q (.impE (.allE 0 (.hyp 1)) (.hyp 0))))
    return .exE goal (.ax .empty) (.exI body 0 (.andI (.hyp 0) elim))
  unless repr == unitRepresentation do throw "unknown carrier representation"
  let .ex template := repr | throw "missing unit point"
  -- First choose e = ∅, then D = {e}. In D,e the respective laws are
  -- hypotheses 1 and 0. Keep existence of e in the target statement.
  let represented := Proof.exI template 1 (.andI (.hyp 1) (.hyp 0))
  let result := Proof.exI body 0 (.andI represented (← unitBody 0 p))
  return .exE goal (.ax .empty) (.exE goal (.allE 0 Examples.singletonProof) result)

/-- The type pass introduces an outer existential only for concrete carriers. -/
def Statement.construct? (st : Statement) : Option (Except String Proof) :=
  match st.goal with
  | .ex body => some (concreteProof body)
  | _ => none

end Brouwser.IZF.Source
