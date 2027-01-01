import Brouwser.IZF.Check

/-! Which set axioms a theory permits and which ones a proof uses. These are
separate facts. A proof accepted with Brouwer's principle may not need it. -/

namespace Brouwser.IZF

/-- Variables are written as indices, with #0 for the innermost binder. -/
def Formula.text (p : Formula) : String := go false p
where
  group (nested : Bool) (s : String) : String := if nested then s!"({s})" else s
  go (nested : Bool) : Formula → String
    | .mem i j => s!"#{i} ∈ #{j}"
    | .eq i j => s!"#{i} = #{j}"
    | .bot => "⊥"
    | .imp p q => group nested s!"{go true p} → {go true q}"
    | .conj p q => group nested s!"{go true p} ∧ {go true q}"
    | .disj p q => group nested s!"{go true p} ∨ {go true q}"
    | .all p => group nested s!"∀ {go true p}"
    | .ex p => group nested s!"∃ {go true p}"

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

/-- An axiom by name. A schema instance also shows the formula supplied to it. -/
def text (a : Axiom) : String :=
  match a with
  | .separation p | .collection p | .setInduction p | .weakContinuity p =>
    s!"{a.label} for {p.text}"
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
