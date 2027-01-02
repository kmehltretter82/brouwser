import Brouwser.IZF.Source
import Brouwser.IZF.SetWitness

/-! Translate a small fragment of elaborated proofs. Every result is a candidate
    for the existing checker, which receives the goal from the separate type pass. -/

namespace Brouwser.IZF.Source
open Lean

/-- Count assumptions more recent than Lean binder i. In the branch of
    Exists.elim, [property, witness] addresses the two halves of one conjunction.
    Only the witness contributes to the count for the older binders. -/
private def hypIndex (ctx : Context) (i : Nat) : Nat :=
  (ctx.take i).countP fun b =>
    b == .premise || b == .graph || b == .element || b == .subset ||
      b == .witness || b == .subsetWitness

private def assumptionAt (ctx : Context) (i : Nat) : Proof :=
  .hyp (hypIndex ctx i)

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

/-- A quantified predicate comes with a proof that it is a subset of D. -/
private def subset? (ctx : Context) (e : Expr) : Option (Nat × Proof) := do
  let .bvar i := e.consumeMData | none
  let h := assumptionAt ctx i
  let bound ← match ctx[i]? with
    | some .subset => some h
    | some .subsetWitness => some (.andL h)
    | _ => none
  return (Context.depth (ctx.take i), bound)

private def shiftVar (cut i : Nat) : Nat :=
  if i < cut then i else i + 1

private def shiftAxiom (cut : Nat) : Axiom → Axiom
  | .separation p => .separation (p.ren (shiftVar (cut + 2)))
  | .collection r => .collection (r.ren (shiftVar (cut + 3)))
  | .setInduction p => .setInduction (p.ren (shiftVar (cut + 1)))
  | .weakContinuity r => .weakContinuity (r.ren (shiftVar (cut + 3)))
  | a => a

/-- Insert one unused hypothesis at index `cut`. -/
private def weakenHyp (cut : Nat) : Proof → Proof
  | .hyp i => .hyp (if i < cut then i else i + 1)
  | .ax a => .ax a
  | .eqRefl i => .eqRefl i
  | .absurd g d => .absurd g (weakenHyp cut d)
  | .impI p d => .impI p (weakenHyp (cut + 1) d)
  | .impE f x => .impE (weakenHyp cut f) (weakenHyp cut x)
  | .andI l r => .andI (weakenHyp cut l) (weakenHyp cut r)
  | .andL d => .andL (weakenHyp cut d)
  | .andR d => .andR (weakenHyp cut d)
  | .orL q d => .orL q (weakenHyp cut d)
  | .orR p d => .orR p (weakenHyp cut d)
  | .orE d l r => .orE (weakenHyp cut d) (weakenHyp (cut + 1) l) (weakenHyp (cut + 1) r)
  | .allI d => .allI (weakenHyp cut d)
  | .allE i d => .allE i (weakenHyp cut d)
  | .exI p i d => .exI p i (weakenHyp cut d)
  | .exE g d b => .exE g (weakenHyp cut d) (weakenHyp (cut + 1) b)
  | .eqSubst p e d => .eqSubst p (weakenHyp cut e) (weakenHyp cut d)
  | .fresh g d => .fresh g (weakenHyp cut d)

/-- Recognize the translated predicate, independently of declaration names.
    All three rules prove ∃ S, ∀ z, z ∈ S ↔ z ∈ D ∧ φ(z). -/
private def setWitness (ctx : Context) (phi : Formula) : Proof := Id.run do
  let d := ctx.depth - 1
  for i in [:ctx.length] do
    if let some (x, bound) := element? ctx (.bvar i) then
      if phi == .eq 0 (x + 1) then
        -- The bound is a hypothesis or its projection, under two new hypotheses.
        return SetWitness.singleton d x (weakenHyp 0 (weakenHyp 0 bound))
    if ctx[i]? == some .graph then
      let f := Context.depth (ctx.take i)
      if phi == SetWitness.rangePred d f then
        return SetWitness.image d f (assumptionAt ctx i)
  return SetWitness.separate d phi

/-- Insert one unused variable at `vCut` and one unused hypothesis at `hCut`. -/
private def weakenBoth (vCut hCut : Nat) : Proof → Proof
  | .hyp i => .hyp (if i < hCut then i else i + 1)
  | .ax a => .ax (shiftAxiom vCut a)
  | .eqRefl i => .eqRefl (shiftVar vCut i)
  | .absurd g d => .absurd (g.ren (shiftVar vCut)) (weakenBoth vCut hCut d)
  | .impI p d => .impI (p.ren (shiftVar vCut)) (weakenBoth vCut (hCut + 1) d)
  | .impE f x => .impE (weakenBoth vCut hCut f) (weakenBoth vCut hCut x)
  | .andI l r => .andI (weakenBoth vCut hCut l) (weakenBoth vCut hCut r)
  | .andL d => .andL (weakenBoth vCut hCut d)
  | .andR d => .andR (weakenBoth vCut hCut d)
  | .orL q d => .orL (q.ren (shiftVar vCut)) (weakenBoth vCut hCut d)
  | .orR p d => .orR (p.ren (shiftVar vCut)) (weakenBoth vCut hCut d)
  | .orE d l r =>
    .orE (weakenBoth vCut hCut d) (weakenBoth vCut (hCut + 1) l) (weakenBoth vCut (hCut + 1) r)
  | .allI d => .allI (weakenBoth (vCut + 1) hCut d)
  | .allE i d => .allE (shiftVar vCut i) (weakenBoth vCut hCut d)
  | .exI p i d => .exI (p.ren (shiftVar (vCut + 1))) (shiftVar vCut i) (weakenBoth vCut hCut d)
  | .exE g d b =>
    .exE (g.ren (shiftVar vCut)) (weakenBoth vCut hCut d) (weakenBoth (vCut + 1) (hCut + 1) b)
  | .eqSubst p e d =>
    .eqSubst (p.ren (shiftVar (vCut + 1))) (weakenBoth vCut hCut e) (weakenBoth vCut hCut d)
  | .fresh g d => .fresh (g.ren (shiftVar vCut)) (weakenBoth (vCut + 1) hCut d)

/-- Specialize totality at a bounded argument. The resulting output comes
    with its bound, the graph entry and uniqueness among all graph entries. -/
private def graphOutput (ctx : Context) (fn arg : Expr) : Except String Proof := do
  let .bvar i := fn.consumeMData | throw (unsupported fn)
  unless ctx[i]? == some .graph do throw (unsupported fn)
  let some (x, bound) := element? ctx arg | throw (unsupported arg)
  return .impE (.allE x (.andR (assumptionAt ctx i))) bound

/-- Translate the witness ⟨f x, rfl⟩ by opening the output supplied by
    totality. Reject other uses of function-valued expressions here. -/
private def graphWitness (ctx : Context) (fn arg d : Expr) (template : Formula) :
    Except String Proof := do
  let r := d.consumeMData
  unless r.isAppOfArity ``Eq.refl 2 || r.isAppOfArity ``rfl 2 do throw (unsupported d)
  let f ← ctx.index .graph fn
  let x ← ctx.index .element arg
  unless template == .conj (.mem 0 ctx.depth) (Brouwer.value (f + 1) (x + 1) 0) do
    throw "expected a graph equation for the output witness"
  let value := Proof.andR (.hyp 0)
  return .exE (.ex template) (← graphOutput ctx fn arg)
    (.exI (template.ren (liftRen Nat.succ)) 0 (.andI (.andL (.hyp 0)) (.andL value)))

/-- For hy.symm.trans hz, compare y and z with the unique output w at x.
    The branch variable w must disappear from the conclusion. -/
private def graphUnique (y z : Nat) (output hy hz : Proof) : Proof :=
  let unique := Proof.andR (.andR (.hyp 0))
  let yw := Proof.impE (.allE (y + 1) unique) (weakenBoth 0 0 hy)
  let zw := Proof.impE (.allE (z + 1) unique) (weakenBoth 0 0 hz)
  let wz := Proof.eqSubst (.eq 0 (z + 2)) zw (.eqRefl (z + 1))
  .exE (.eq y z) output (.eqSubst (.eq (y + 2) 0) wz yw)

private def mentions (v : Nat) : Formula → Bool
  | .mem i j | .eq i j => i == v || j == v
  | .bot => false
  | .imp p q | .conj p q | .disj p q => mentions v p || mentions v q
  | .all p | .ex p => mentions (v + 1) p

/-- Replace membership `x ∈ B` by the separating predicate `phi` instantiated at `x`. -/
private def substPred (bVar : Nat) (phi : Formula) : Formula → Except String Formula
  | .mem x j =>
    if x == bVar then throw "separated set cannot appear as an element"
    else if j == bVar then return phi.ren (fun | 0 => x | k + 1 => k + bVar + 1)
    else return .mem x j
  | .eq i j =>
    if i == bVar || j == bVar then throw "separated set cannot appear in equality"
    else return .eq i j
  | .bot => return .bot
  | .imp p q => return .imp (← substPred bVar phi p) (← substPred bVar phi q)
  | .conj p q => return .conj (← substPred bVar phi p) (← substPred bVar phi q)
  | .disj p q => return .disj (← substPred bVar phi p) (← substPred bVar phi q)
  | .all body => return .all (← substPred (bVar + 1) phi body)
  | .ex body => return .ex (← substPred (bVar + 1) phi body)

/-- Element bounds available inside a separation branch: `(var, hyp, isWitness)`. -/
private def initialBounds (ctx : Context) : List (Nat × Nat × Bool) :=
  (List.range ctx.length).filterMap fun i =>
    match (ctx[i]? : Option Binder) with
    | some .element => some (Context.depth (ctx.take i) + 1, hypIndex ctx i + 1, false)
    | some .witness => some (Context.depth (ctx.take i) + 1, hypIndex ctx i + 1, true)
    | _ => none

private def shiftBoundsHyp (bs : List (Nat × Nat × Bool)) : List (Nat × Nat × Bool) :=
  bs.map fun (v, h, w) => (v, h + 1, w)

private def shiftBoundsBoth (bs : List (Nat × Nat × Bool)) : List (Nat × Nat × Bool) :=
  bs.map fun (v, h, w) => (v + 1, h + 1, w)

/-- Rewrite a proof across the defining equivalence `∀ z, z ∈ B ↔ z ∈ D ∧ phi(z)`
    supplied by Separation. When `toSet` is true, converts `f[phi]` to `f[B]`;
    otherwise converts `f[B]` to `f[phi]`. -/
private partial def convert (toSet : Bool) (bVar sepHyp dVar : Nat)
    (bounds : List (Nat × Nat × Bool)) (phi : Formula) (f : Formula) (d : Proof) :
    Except String Proof := do
  if !mentions bVar f then return d
  match f with
  | .mem x j =>
    unless j == bVar && x != bVar do throw "unsupported occurrence of separated set"
    let some (_, h, isW) := bounds.find? (fun e => e.1 == x)
      | throw "missing domain bound for separated predicate"
    let bound := if isW then Proof.andL (.hyp h) else .hyp h
    if toSet then
      return .impE (.andR (.allE x (.hyp sepHyp))) (.andI bound d)
    return .andR (.impE (.andL (.allE x (.hyp sepHyp))) d)
  | .imp p q =>
    let pDst ← if toSet then pure p else substPred bVar phi p
    let bs' := shiftBoundsHyp bounds
    let arg ← convert (!toSet) bVar (sepHyp + 1) dVar bs' phi p (.hyp 0)
    let res ← convert toSet bVar (sepHyp + 1) dVar bs' phi q (.impE (weakenHyp 0 d) arg)
    return .impI pDst res
  | .conj p q =>
    let l ← convert toSet bVar sepHyp dVar bounds phi p (.andL d)
    let r ← convert toSet bVar sepHyp dVar bounds phi q (.andR d)
    return .andI l r
  | .disj p q =>
    let pDst ← if toSet then pure p else substPred bVar phi p
    let qDst ← if toSet then pure q else substPred bVar phi q
    let bs' := shiftBoundsHyp bounds
    let l ← convert toSet bVar (sepHyp + 1) dVar bs' phi p (.hyp 0)
    let r ← convert toSet bVar (sepHyp + 1) dVar bs' phi q (.hyp 0)
    return .orE d (.orL qDst l) (.orR pDst r)
  | .all (.imp (.mem 0 d') body) =>
    unless d' == dVar + 1 do throw "unsupported universal quantifier over separated set"
    let bs' := (0, 0, false) :: shiftBoundsBoth bounds
    let res := Proof.impE (.allE 0 (weakenBoth 0 0 d)) (.hyp 0)
    let inner ← convert toSet (bVar + 1) (sepHyp + 1) (dVar + 1) bs' phi body res
    return .allI (.impI (.mem 0 d') inner)
  | .ex (.conj (.mem 0 d') body) =>
    unless d' == dVar + 1 do throw "unsupported existential quantifier over separated set"
    let bodyDst ← if toSet then pure body else substPred (bVar + 1) phi body
    let goal := Formula.ex (.conj (.mem 0 d') bodyDst)
    let bs' := (0, 0, true) :: shiftBoundsBoth bounds
    let inner ← convert toSet (bVar + 1) (sepHyp + 1) (dVar + 1) bs' phi body (.andR (.hyp 0))
    let tpl := (Formula.conj (.mem 0 d') bodyDst).ren (liftRen Nat.succ)
    return .exE goal d (.exI tpl 0 (.andI (.andL (.hyp 0)) inner))
  | .all (.imp sub body) =>
    unless sub == subsetCarrier (dVar + 1) do
      throw "unsupported predicate universal quantifier over separated set"
    let bs' := shiftBoundsBoth bounds
    let res := Proof.impE (.allE 0 (weakenBoth 0 0 d)) (.hyp 0)
    let inner ← convert toSet (bVar + 1) (sepHyp + 1) (dVar + 1) bs' phi body res
    return .allI (.impI sub inner)
  | .ex (.conj sub body) =>
    unless sub == subsetCarrier (dVar + 1) do
      throw "unsupported predicate existential quantifier over separated set"
    let bodyDst ← if toSet then pure body else substPred (bVar + 1) phi body
    let goal := Formula.ex (.conj sub bodyDst)
    let bs' := shiftBoundsBoth bounds
    let inner ← convert toSet (bVar + 1) (sepHyp + 1) (dVar + 1) bs' phi body (.andR (.hyp 0))
    let tpl := (Formula.conj sub bodyDst).ren (liftRen Nat.succ)
    return .exE goal d (.exI tpl 0 (.andI (.andL (.hyp 0)) inner))
  | _ => throw "unsupported formula over separated set"

/-- Does a supported rule have more arguments than it needs? Its result is then a
    function, as in h.1 h.2, and the last argument is an ordinary application. -/
private def yieldsFunction (rule : Name) (args : Nat) : Bool :=
  match rule with
  | ``False.elim | ``False.rec => args > 2
  | ``And.left | ``And.right | ``Iff.mp | ``Iff.mpr => args > 3
  | ``absurd => args > 4
  | ``Exists.elim => args > 5
  | ``Or.elim | ``Eq.subst | ``Eq.rec | ``Eq.ndrec => args > 6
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
    let leading := ctx.all fun b => b == .carrier || b == .predicate || b == .graph
    if leading && ctx.isEndomap dom then
      return .allI (.impI (Brouwer.sequence 0 ctx.depth) (← proofTerm (.graph :: ctx) body))
    if ctx.isPredicate dom then
      if leading then
        return .allI (← proofTerm (.predicate :: ctx) body)
      return .allI (.impI (subsetCarrier ctx.depth) (← proofTerm (.subset :: ctx) body))
    if ctx.isCarrier dom then
      return .allI (.impI (.mem 0 ctx.depth) (← proofTerm (.element :: ctx) body))
    return .impI (← proposition ctx dom) (← proofTerm (.premise :: ctx) body)
  | .app fn x =>
    match e.getAppFn.consumeMData, e.getAppArgs with
    | .const ``Exists.intro _, #[dom, pred, witness, d] =>
      if ctx.isCarrier dom then
        let template ← existentialBody ctx dom pred
        if let .app g arg := witness.consumeMData then
          return ← graphWitness ctx g arg d template
        let some (i, bound) := element? ctx witness | throw (unsupported witness)
        return .exI template i (.andI bound (← proofTerm ctx d))
      if ctx.isPredicate dom then
        if let some (i, bound) := subset? ctx witness then
          let template ← existentialBody ctx dom pred
          return .exI template i (.andI bound (← proofTerm ctx d))
        let .lam _ _ bodyExpr _ := pred.consumeMData
          | throw s!"unsupported predicate existential: {unsupported pred}"
        let phi ← predicateBody ctx witness
        let bodyF ← proposition (.subset :: ctx) bodyExpr
        let template := Formula.conj (subsetCarrier ctx.depth) bodyF
        let goal := Formula.ex template
        let existence := setWitness ctx phi
        let subB : Proof :=
          .allI (.impI (.mem 0 1) (.andL (.impE (.andL (.allE 0 (.hyp 1))) (.hyp 0))))
        let dShifted := weakenBoth 0 0 (← proofTerm ctx d)
        let bodyB ← convert true 0 0 ctx.depth (initialBounds ctx) phi bodyF dShifted
        let shiftedTpl := template.ren (liftRen Nat.succ)
        return .exE goal existence (.exI shiftedTpl 0 (.andI subB bodyB))
      throw (unsupported dom)
    | .const ``Exists.elim _, #[dom, _, goal, d, branch] =>
      let wKind ←
        if ctx.isCarrier dom then pure Binder.witness
        else if ctx.isPredicate dom then pure Binder.subsetWitness
        else throw (unsupported dom)
      let .lam _ _ inner _ := branch.consumeMData | throw "expected a witness binder"
      let .lam _ _ body _ := inner.consumeMData | throw "expected a witness property"
      return .exE (← proposition ctx goal) (← proofTerm ctx d)
        (← proofTerm (.property :: wKind :: ctx) body)
    | .const ``And.intro _, #[_, _, a, b] =>
      return .andI (← proofTerm ctx a) (← proofTerm ctx b)
    | .const ``And.left _, #[_, _, d] => return .andL (← proofTerm ctx d)
    | .const ``And.right _, #[_, _, d] => return .andR (← proofTerm ctx d)
    | .const ``Iff.intro _, #[_, _, a, b] =>
      return .andI (← proofTerm ctx a) (← proofTerm ctx b)
    | .const ``Iff.mp _, #[_, _, d] => return .andL (← proofTerm ctx d)
    | .const ``Iff.mpr _, #[_, _, d] => return .andR (← proofTerm ctx d)
    | .const ``Iff.rfl _, #[a] =>
      let p ← proposition ctx a
      return .andI (.impI p (.hyp 0)) (.impI p (.hyp 0))
    | .const ``Or.inl _, #[_, b, d] =>
      return .orL (← proposition ctx b) (← proofTerm ctx d)
    | .const ``Or.inr _, #[a, _, d] =>
      return .orR (← proposition ctx a) (← proofTerm ctx d)
    | .const ``Or.elim _, #[_, _, _, d, l, r] =>
      let branch := fun b =>
        match b.consumeMData with
        | .lam _ _ body _ => proofTerm (.premise :: ctx) body
        | _ => return .impE (weakenHyp 0 (← proofTerm ctx b)) (.hyp 0)
      return .orE (← proofTerm ctx d) (← branch l) (← branch r)
    | .const ``False.elim _, #[goal, d] =>
      return .absurd (← proposition ctx goal) (← proofTerm ctx d)
    | .const ``False.rec _, #[motive, d] =>
      let .lam _ _ body _ := motive.consumeMData | throw "expected a False motive"
      if body.hasLooseBVar 0 then throw "dependent False motive is unsupported"
      return .absurd (← proposition ctx (body.lowerLooseBVars 1 1)) (← proofTerm ctx d)
    | .const ``absurd _, #[_, goal, hp, hnp] =>
      return .absurd (← proposition ctx goal) (.impE (← proofTerm ctx hnp) (← proofTerm ctx hp))
    | .const ``Eq.refl _, #[dom, a] | .const ``rfl _, #[dom, a] =>
      unless ctx.isCarrier dom do throw s!"unsupported equality domain: {unsupported dom}"
      return .eqRefl (← ctx.index .element a)
    | .const ``Eq.subst _, #[dom, motive, _, _, eq, d] =>
      unless ctx.isCarrier dom do throw s!"unsupported equality domain: {unsupported dom}"
      return .eqSubst (← predicateBody ctx motive) (← proofTerm ctx eq) (← proofTerm ctx d)
    | .const ``Eq.ndrec _, #[dom, _, motive, d, _, eq] =>
      unless ctx.isCarrier dom do throw s!"unsupported equality domain: {unsupported dom}"
      return .eqSubst (← predicateBody ctx motive) (← proofTerm ctx eq) (← proofTerm ctx d)
    | .const ``Eq.rec _, #[dom, _, motive, d, _, eq] =>
      unless ctx.isCarrier dom do throw s!"unsupported equality domain: {unsupported dom}"
      let .lam _ d1 inner _ := motive.consumeMData | throw "expected an Eq.rec motive"
      unless ctx.isCarrier d1 do throw s!"unsupported equality domain: {unsupported d1}"
      let .lam _ _ body _ := inner.consumeMData | throw "expected an Eq.rec motive"
      if body.hasLooseBVar 0 then throw "dependent equality motive is unsupported"
      let tpl ← proposition (.element :: ctx) (body.lowerLooseBVars 1 1)
      return .eqSubst tpl (← proofTerm ctx eq) (← proofTerm ctx d)
    | .const ``Eq.symm _, #[dom, a, _, eq] =>
      unless ctx.isCarrier dom do throw s!"unsupported equality domain: {unsupported dom}"
      let ai ← ctx.index .element a
      return .eqSubst (.eq 0 (ai + 1)) (← proofTerm ctx eq) (.eqRefl ai)
    | .const ``Eq.trans _, #[dom, a, middle, b, e1, e2] =>
      unless ctx.isCarrier dom do throw s!"unsupported equality domain: {unsupported dom}"
      if let .app g arg := middle.consumeMData then
        let left := e1.consumeMData
        unless left.isAppOfArity ``Eq.symm 4 do throw (unsupported e1)
        return graphUnique (← ctx.index .element a) (← ctx.index .element b)
          (← graphOutput ctx g arg) (← proofTerm ctx left.appArg!) (← proofTerm ctx e2)
      let ai ← ctx.index .element a
      return .eqSubst (.eq (ai + 1) 0) (← proofTerm ctx e2) (← proofTerm ctx e1)
    | .const n _, args => unless yieldsFunction n args.size do throw (unsupported e)
    | _, _ => pure ()
    let f ← proofTerm ctx fn
    if let some (i, bound) := element? ctx x then
      return .impE (.allE i f) bound
    if let some (i, bound) := subset? ctx x then
      return .impE (.allE i f) bound
    return .impE f (← proofTerm ctx x)
  | .proj ``And 0 d | .proj ``Iff 0 d => return .andL (← proofTerm ctx d)
  | .proj ``And 1 d | .proj ``Iff 1 d => return .andR (← proofTerm ctx d)
  | _ => throw (unsupported e)

end Brouwser.IZF.Source
