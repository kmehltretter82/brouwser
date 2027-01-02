import Brouwser.IZF.Check

/-! Which set axioms a theory permits and which ones a proof uses. These are
separate facts. A proof accepted with Brouwer's principle may not need it. -/

namespace Brouwser.IZF

/-- With names, count local quantifiers separately from schema arguments.
    Parameters outside the schema are numbered from the nearest one. -/
private def Formula.render (args : Option (List String)) (p : Formula) : String := go 0 false p
where
  varName (depth i : Nat) : String :=
    match args with
    | none => s!"#{i}"
    | some names =>
      if i < depth then s!"u{depth - i - 1}"
      else names[i - depth]?.getD s!"param{i - depth - names.length}"
  binder (depth : Nat) : String := if args.isSome then s!" u{depth}," else ""
  group (nested : Bool) (s : String) : String := if nested then s!"({s})" else s
  go (d : Nat) (nested : Bool) : Formula → String
    | .mem i j => s!"{varName d i} ∈ {varName d j}"
    | .eq i j => s!"{varName d i} = {varName d j}"
    | .bot => "⊥"
    | .imp p q => group nested s!"{go d true p} → {go d true q}"
    | .conj p q => group nested s!"{go d true p} ∧ {go d true q}"
    | .disj p q => group nested s!"{go d true p} ∨ {go d true q}"
    | .all p => group nested s!"∀{binder d} {go (d+1) true p}"
    | .ex p => group nested s!"∃{binder d} {go (d+1) true p}"

/-- Index zero denotes the innermost binder. -/
def Formula.text (p : Formula) : String := p.render none

namespace Axiom

def label : Axiom → String
  | .extensionality => "Extensionality"
  | .empty => "Empty Set"
  | .pairing => "Pairing"
  | .union => "Union"
  | .powerset => "Powerset"
  | .infinity => "Infinity"
  | .separation _ => "Separation"
  | .collection _ => "Collection"
  | .setInduction _ => "Set Induction"
  | .weakContinuity _ => "WC-N"

/-- Show both the named schema argument and the exact indexed formula. -/
def text (a : Axiom) : String :=
  let showArg := fun (args : List String) (p : Formula) =>
    s!"{a.label} for {p.render (some args)} [{p.text}]"
  match a with
  | .separation p => showArg ["z", "A"] p
  | .collection p => showArg ["y", "x", "A"] p
  | .setInduction p => showArg ["x"] p
  | .weakContinuity p => showArg ["n", "a", "ω"] p
  | _ => a.label

/-- Forget the formula supplied to a schema. -/
def kind : Axiom → Axiom
  | .separation _ => .separation .bot
  | .collection _ => .collection .bot
  | .setInduction _ => .setInduction .bot
  | .weakContinuity _ => .weakContinuity .bot
  | a => a

/-- One instance for each label. -/
def kinds : List Axiom :=
  [.extensionality, .empty, .pairing, .union, .powerset, .infinity,
   .separation .bot, .collection .bot, .setInduction .bot, .weakContinuity .bot]

/-- The list leaves nothing out. Every axiom is represented by an entry with
the same label and the same permission in every theory. -/
theorem kind_represents (a : Axiom) :
    a.kind ∈ kinds ∧ a.kind.label = a.label ∧ ∀ t : Theory, t.allows a.kind = t.allows a := by
  cases a <;> exact ⟨by simp [kinds, kind], rfl, fun t => by cases t <;> rfl⟩

end Axiom

/-- Computed from the policy that the checker enforces. -/
def Theory.permitted (t : Theory) : List String :=
  (Axiom.kinds.filter t.allows).map Axiom.label

/-- Every axiom node in the proof tree, in order. There is no default case,
so a new proof rule requires a decision here. -/
def Proof.axiomNodes : Proof → List Axiom
  | .ax a => [a]
  | .hyp _ | .eqRefl _ => []
  | .absurd _ d | .impI _ d | .andL d | .andR d | .orL _ d | .orR _ d
  | .allI d | .allE _ d | .exI _ _ d | .fresh _ d => d.axiomNodes
  | .impE d e | .andI d e | .exE _ d e | .eqSubst _ d e => d.axiomNodes ++ e.axiomNodes
  | .orE d l r => d.axiomNodes ++ l.axiomNodes ++ r.axiomNodes

/-- The distinct axiom instances used. -/
def Proof.axioms (d : Proof) : List Axiom := d.axiomNodes.eraseDups

def report (t : Theory) (d : Proof) : String :=
  let list := fun (sep : String) (xs : List String) =>
    if xs.isEmpty then " none" else sep ++ String.intercalate ("," ++ sep) xs
  s!"permitted axioms:{list " " t.permitted}\n\
    axiom instances used:{list "\n  " (d.axioms.map Axiom.text)}"

end Brouwser.IZF
