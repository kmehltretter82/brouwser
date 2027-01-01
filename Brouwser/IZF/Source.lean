import Brouwser.IZF.Check
import Lean.Expr

/-! Translate the elaborated type of a theorem over one arbitrary carrier.
    Read only the supported syntax. In particular, never unfold a definition
    to guess what a source type or an opaque predicate means. -/

namespace Brouwser.IZF.Source
open Lean

/-- Lean counts every binder. The checker numbers sets and assumptions separately.
    An element binder contributes both a set and evidence of membership in D. -/
inductive Binder where
  | carrier | predicate | element | premise
  /-- In an existential branch these two Lean binders share one IZF hypothesis. -/
  | witness | property
  deriving BEq

abbrev Context := List Binder

def Context.depth (ctx : Context) : Nat := ctx.countP (fun b => b != .premise && b != .property)

def Context.isCarrier (ctx : Context) (e : Expr) : Bool :=
  match e.consumeMData with
  | .bvar i => ctx[i]? == some .carrier
  | _ => false

def Context.isPredicate (ctx : Context) (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ dom (.sort .zero) _ => ctx.isCarrier dom
  | _ => false

def unsupported (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .const n _ => s!"unsupported dependency {n}"
  | .bvar i => s!"unsupported use of bound variable #{i}"
  | _ => s!"unsupported expression {e}"

/-- The first-order variable for a given Lean variable. Premises occupy no slot. -/
def Context.index (ctx : Context) (kind : Binder) (e : Expr) : Except String Nat := do
  let .bvar i := e.consumeMData | throw (unsupported e)
  unless ctx[i]? == some kind || (kind == .element && ctx[i]? == some .witness) do
    throw (unsupported e)
  return Context.depth (ctx.take i)

mutual

/-- Translate a proposition after the carrier and predicate parameters.
    Under a new element binder, D (the outermost variable) has index ctx.depth. -/
partial def proposition (ctx : Context) (e : Expr) : Except String Formula := do
  match e.consumeMData with
  | .forallE _ dom body _ =>
    if ctx.isCarrier dom then
      return .all (.imp (.mem 0 ctx.depth) (← proposition (.element :: ctx) body))
    if body.hasLooseBVar 0 then throw s!"dependent premise with {unsupported dom}"
    return .imp (← proposition ctx dom) (← proposition (.premise :: ctx) body)
  | .app (.app (.const ``Exists _) dom) pred =>
    return .ex (← existentialBody ctx dom pred)
  | .app (.app (.const ``And _) a) b =>
    return .conj (← proposition ctx a) (← proposition ctx b)
  | .app f x =>
    let i ← ctx.index .predicate f
    return .mem (← ctx.index .element x) i
  | _ => throw (unsupported e)

/-- Use the same bounded template for the statement and for witness introduction.
    Both `Exists P` and `∃ x, P x` occur in elaborated terms. -/
partial def existentialBody (ctx : Context) (dom pred : Expr) : Except String Formula := do
  unless ctx.isCarrier dom do throw s!"unsupported existential domain: {unsupported dom}"
  let body ← match pred.consumeMData with
    | .lam _ _ body _ => proposition (.element :: ctx) body
    | _ => do pure (.mem 0 ((← ctx.index .predicate pred) + 1))
  return .conj (.mem 0 ctx.depth) body

end

structure Statement where
  parameters : List Name
  goal : Formula

/-- Only the leading carrier and unary predicates become unrestricted sets.
    Parameter names are retained solely for reporting. -/
def statement (type : Expr) : Except String Statement := do
  let .forallE carrier (.sort (.succ _)) body _ := type.consumeMData
    | throw "expected a theorem with a leading carrier parameter of type Type u"
  let mut ctx : Context := [.carrier]
  let mut names := [carrier]
  let mut rest := body
  repeat
    let .forallE n dom tail _ := rest.consumeMData | break
    unless ctx.isPredicate dom do break
    names := n :: names
    ctx := .predicate :: ctx
    rest := tail
  let p ← proposition ctx rest
  return ⟨names.reverse, names.foldl (fun q _ => Formula.all q) p⟩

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
  render (vars : List String) : Formula → String
    | .mem i j => s!"{vars[i]?.getD "?"} ∈ {vars[j]?.getD "?"}"
    | .eq i j => s!"{vars[i]?.getD "?"} = {vars[j]?.getD "?"}"
    | .bot => "⊥"
    | .imp a b => s!"({render vars a} → {render vars b})"
    | .conj a b => s!"({render vars a} ∧ {render vars b})"
    | .disj a b => s!"({render vars a} ∨ {render vars b})"
    | .all body =>
      let n := if vars.length < st.parameters.length then parameterName vars.length
               else s!"x{vars.length - st.parameters.length}"
      s!"(∀ {n}, {render (n :: vars) body})"
    | .ex body =>
      let n := s!"x{vars.length - st.parameters.length}"
      s!"(∃ {n}, {render (n :: vars) body})"

end Brouwser.IZF.Source
