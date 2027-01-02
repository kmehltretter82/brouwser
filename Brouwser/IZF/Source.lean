import Brouwser.IZF.Check
import Lean.Expr

/-! Translate the elaborated type of a theorem over one carrier.
    Read only the supported syntax. In particular, never unfold a definition
    to guess what a source type or an opaque predicate means. -/

namespace Brouwser.IZF.Source
open Lean

/-- Lean counts every binder. The checker numbers sets and assumptions separately.
    An element binder contributes both a set and evidence of membership in D.
    A predicate quantified inside a proposition contributes a set and evidence
    that it is a subset of D. -/
inductive Binder where
  | carrier | predicate | graph | element | subset | premise
  | emptyCarrier | unitCarrier
  /-- In an existential branch these two Lean binders share one IZF hypothesis. -/
  | witness | subsetWitness | property
  deriving BEq

abbrev Context := List Binder

def Context.depth (ctx : Context) : Nat := ctx.countP (fun b => b != .premise && b != .property)

/-- Under a new predicate binder at index 0, `D` has index `d` and `∀ z, z ∈ Q → z ∈ D`
    places `D` at `d + 1`. -/
def subsetCarrier (d : Nat) : Formula :=
  .all (.imp (.mem 0 1) (.mem 0 (d + 1)))

def Context.isCarrier (ctx : Context) (e : Expr) : Bool :=
  match e.consumeMData with
  | .bvar i => ctx[i]? == some .carrier
  | .const ``Empty _ => ctx.contains .emptyCarrier
  | .const ``Unit _ => ctx.contains .unitCarrier
  | _ => false

def Context.isPredicate (ctx : Context) (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ dom (.sort .zero) _ => ctx.isCarrier dom
  | _ => false

/-- A leading endofunction is represented by a total, single-valued graph on D. -/
def Context.isEndomap (ctx : Context) (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ dom cod _ => ctx.isCarrier dom && Context.isCarrier (.element :: ctx) cod
  | _ => false

def unsupported (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .const n _ => s!"unsupported dependency {n}"
  | .bvar i => s!"unsupported use of bound variable #{i}"
  | _ => s!"unsupported expression {e}"

private def Binder.matchesKind (kind actual : Binder) : Bool :=
  actual == kind ||
  (kind == .element && actual == .witness) ||
  (kind == .predicate && (actual == .subset || actual == .subsetWitness))

/-- The first-order variable for a given Lean variable. Premises occupy no slot. -/
def Context.index (ctx : Context) (kind : Binder) (e : Expr) : Except String Nat := do
  let .bvar i := e.consumeMData | throw (unsupported e)
  let some actual := ctx[i]? | throw (unsupported e)
  unless kind.matchesKind actual do throw (unsupported e)
  return Context.depth (ctx.take i)

mutual

/-- Translate a proposition after the carrier and predicate parameters.
    Under a new element or subset binder, D (the outermost variable) has index ctx.depth. -/
partial def proposition (ctx : Context) (e : Expr) : Except String Formula := do
  let e := e.consumeMData
  match e with
  | .const ``False _ => return .bot
  | .forallE _ dom body _ =>
    if ctx.isCarrier dom then
      return .all (.imp (.mem 0 ctx.depth) (← proposition (.element :: ctx) body))
    if ctx.isPredicate dom then
      return .all (.imp (subsetCarrier ctx.depth) (← proposition (.subset :: ctx) body))
    if body.hasLooseBVar 0 then throw s!"dependent premise with {unsupported dom}"
    return .imp (← proposition ctx dom) (← proposition (.premise :: ctx) body)
  | .app f x =>
    match e.getAppFn.consumeMData, e.getAppArgs with
    | .const ``Not _, #[p] =>
      return .neg (← proposition ctx p)
    | .const ``Exists _, #[dom, pred] =>
      return .ex (← existentialBody ctx dom pred)
    | .const ``And _, #[a, b] =>
      return .conj (← proposition ctx a) (← proposition ctx b)
    | .const ``Or _, #[a, b] =>
      return .disj (← proposition ctx a) (← proposition ctx b)
    | .const ``Iff _, #[a, b] =>
      return .iff (← proposition ctx a) (← proposition ctx b)
    | .const ``Eq _, #[dom, a, b] =>
      unless ctx.isCarrier dom do throw s!"unsupported equality domain: {unsupported dom}"
      -- At bounded x,y the equation f x = y denotes graph membership.
      if let .app g arg := a.consumeMData then
        let f ← ctx.index .graph g
        return Brouwer.value f (← ctx.index .element arg) (← ctx.index .element b)
      return .eq (← ctx.index .element a) (← ctx.index .element b)
    | .lam _ dom body _, #[arg] =>
      unless ctx.isCarrier dom do throw (unsupported f)
      let _ ← ctx.index .element arg
      proposition ctx (body.instantiate1 arg.consumeMData)
    | _, _ =>
      let i ← ctx.index .predicate f
      return .mem (← ctx.index .element x) i
  | _ => throw (unsupported e)

/-- Translate a unary predicate `α → Prop` as a formula with variable 0 for the element. -/
partial def predicateBody (ctx : Context) (e : Expr) : Except String Formula := do
  match e.consumeMData with
  | .lam _ dom body _ =>
    unless ctx.isCarrier dom do throw (unsupported dom)
    proposition (.element :: ctx) body
  | _ =>
    let i ← ctx.index .predicate e
    return .mem 0 (i + 1)

/-- Use the same bounded template for the statement and for witness introduction.
    Both `Exists P` and `∃ x, P x` occur in elaborated terms. -/
partial def existentialBody (ctx : Context) (dom pred : Expr) : Except String Formula := do
  if ctx.isCarrier dom then
    return .conj (.mem 0 ctx.depth) (← predicateBody ctx pred)
  if ctx.isPredicate dom then
    let .lam _ _ body _ := pred.consumeMData
      | throw s!"unsupported predicate existential: {unsupported pred}"
    return .conj (subsetCarrier ctx.depth) (← proposition (.subset :: ctx) body)
  throw s!"unsupported existential domain: {unsupported dom}"

end

structure Statement where
  parameters : List Name
  goal : Formula

/-- Under D, exhibit an empty set e with D = {e}. -/
def unitRepresentation : Formula :=
  .ex (.conj (.all (.neg (.mem 0 1))) (.all (.iff (.mem 0 2) (.eq 0 1))))

/-- A closed theorem starting with a quantifier over Empty or Unit must
    exhibit a carrier with the required representation as well as the property. -/
private def concreteStatement (type : Expr) : Except String Statement := do
  let dom ← match type.consumeMData with
    | .forallE _ dom _ _ => pure dom
    | e =>
      unless e.isAppOfArity ``Exists 2 do throw (unsupported e)
      pure e.appFn!.appArg!
  let (name, kind, repr) ← match dom.consumeMData with
    | .const ``Empty _ => pure (``Empty, Binder.emptyCarrier, Formula.all (.neg (.mem 0 1)))
    | .const ``Unit _ => pure (``Unit, Binder.unitCarrier, unitRepresentation)
    | _ => throw s!"expected a leading carrier parameter, Empty or Unit, got {dom}"
  return ⟨[name], .ex (.conj repr (← proposition [kind] type))⟩

/-- Endomaps require a graph premise. Only the leading carrier and unary
    predicates become unrestricted sets. Names are retained solely for reporting. -/
def statement (type : Expr) : Except String Statement := do
  let .forallE carrier (.sort (.succ _)) body _ := type.consumeMData
    | return ← concreteStatement type
  let mut ctx : Context := [.carrier]
  let mut names := [carrier]
  let mut bounds : List (Option Formula) := [none]
  let mut rest := body
  repeat
    let .forallE n dom tail _ := rest.consumeMData | break
    if ctx.isPredicate dom then
      bounds := none :: bounds
      ctx := .predicate :: ctx
    else if ctx.isEndomap dom then
      bounds := some (Brouwer.sequence 0 ctx.depth) :: bounds
      ctx := .graph :: ctx
    else break
    names := n :: names
    rest := tail
  let p ← proposition ctx rest
  let goal := bounds.foldl (fun q bound => Formula.all (bound.elim q fun b => .imp b q)) p
  return ⟨names.reverse, goal⟩

private def parameterName : Nat → String
  | 0 => "D"
  | 1 => "A"
  | 2 => "B"
  | 3 => "C"
  | i => s!"P{i}"

/-- Print the actual translated formula, including every domain restriction. -/
def Statement.describe (st : Statement) : String :=
  let names := st.parameters.zipIdx.map fun (n, i) => s!"{n} ↦ {parameterName i}"
  String.intercalate ", " names ++ "\n" ++ render [] st.goal
where
  binderName (depth : Nat) : String :=
    if depth < st.parameters.length then parameterName depth
    else s!"x{depth - st.parameters.length}"
  render (vars : List String) : Formula → String
    | .mem i j => s!"{vars[i]?.getD "?"} ∈ {vars[j]?.getD "?"}"
    | .eq i j => s!"{vars[i]?.getD "?"} = {vars[j]?.getD "?"}"
    | .bot => "⊥"
    | .imp a b => s!"({render vars a} → {render vars b})"
    | .conj a b => s!"({render vars a} ∧ {render vars b})"
    | .disj a b => s!"({render vars a} ∨ {render vars b})"
    | .all body =>
      let n := binderName vars.length
      s!"(∀ {n}, {render (n :: vars) body})"
    | .ex body =>
      let n := binderName vars.length
      s!"(∃ {n}, {render (n :: vars) body})"

end Brouwser.IZF.Source
