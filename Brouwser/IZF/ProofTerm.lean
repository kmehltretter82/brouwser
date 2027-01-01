import Brouwser.IZF.Source

/-! Translate a small fragment of elaborated proofs. Every result is a candidate
    for the existing checker, which receives the goal from the separate type pass. -/

namespace Brouwser.IZF.Source
open Lean

/-- Count assumptions more recent than Lean binder i. In the branch of
    Exists.elim, [property, witness] addresses the two halves of one conjunction.
    Only the witness contributes to the count for the older binders. -/
private def assumptionAt (ctx : Context) (i : Nat) : Proof :=
  .hyp ((ctx.take i).countP fun b => b == .premise || b == .element || b == .witness)

/-- A Lean element comes with a proof of its domain bound, even for an
    existential witness. There is no default element of the carrier. -/
private def element? (ctx : Context) (e : Expr) : Option (Nat × Proof) := do
  let .bvar i := e.consumeMData | none
  let h := assumptionAt ctx i
  let bound ← match ctx[i]? with
    | some .element => some h
    | some .witness => some (.andL h)
    | _ => none
  return (Context.depth (ctx.take i), bound)

/-- Does a supported rule have more arguments than it needs? Its result is then a
    function, as in h.1 h.2, and the last argument is an ordinary application. -/
private def yieldsFunction (rule : Name) (args : Nat) : Bool :=
  match rule with
  | ``And.left | ``And.right => args > 3
  | ``Exists.elim => args > 5
  | _ => false

/-- No unfolding or fallback to axioms. A reference to a theorem outside the
    fragment is an unsupported dependency, even if its statement translates. -/
partial def proofTerm (ctx : Context) (e : Expr) : Except String Proof := do
  let e := e.consumeMData
  match e with
  | .bvar i =>
    match ctx[i]? with
    | some .premise => return assumptionAt ctx i
    | some .property => return .andR (assumptionAt ctx i)
    | _ => throw (unsupported e)
  | .lam _ dom body _ =>
    if ctx.isEmpty then
      unless dom.isSort do throw "expected a carrier binder"
      return .allI (← proofTerm [.carrier] body)
    if ctx.isPredicate dom then return .allI (← proofTerm (.predicate :: ctx) body)
    if ctx.isCarrier dom then
      return .allI (.impI (.mem 0 ctx.depth) (← proofTerm (.element :: ctx) body))
    return .impI (← proposition ctx dom) (← proofTerm (.premise :: ctx) body)
  | .app fn x =>
    match e.getAppFn, e.getAppArgs with
    | .const ``Exists.intro _, #[dom, pred, x, d] =>
      let some (i, bound) := element? ctx x | throw (unsupported x)
      let template ← existentialBody ctx dom pred
      return .exI template i (.andI bound (← proofTerm ctx d))
    | .const ``Exists.elim _, #[dom, _, goal, d, branch] =>
      unless ctx.isCarrier dom do throw (unsupported dom)
      let .lam _ _ inner _ := branch.consumeMData | throw "expected a witness binder"
      let .lam _ _ body _ := inner.consumeMData | throw "expected a witness property"
      return .exE (← proposition ctx goal) (← proofTerm ctx d)
        (← proofTerm (.property :: .witness :: ctx) body)
    | .const ``And.intro _, #[_, _, a, b] =>
      return .andI (← proofTerm ctx a) (← proofTerm ctx b)
    | .const ``And.left _, #[_, _, d] => return .andL (← proofTerm ctx d)
    | .const ``And.right _, #[_, _, d] => return .andR (← proofTerm ctx d)
    | .const n _, args => unless yieldsFunction n args.size do throw (unsupported e)
    | _, _ => pure ()
    let f ← proofTerm ctx fn
    if let some (i, bound) := element? ctx x then
      return .impE (.allE i f) bound
    return .impE f (← proofTerm ctx x)
  | .proj ``And 0 d => return .andL (← proofTerm ctx d)
  | .proj ``And 1 d => return .andR (← proofTerm ctx d)
  | _ => throw (unsupported e)

end Brouwser.IZF.Source
