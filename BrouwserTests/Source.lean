import BrouwserTests.Transfer
import BrouwserTests.Complement
import Brouwser.IZF.Translate

namespace Brouwser.IZF.Tests
open Lean

theorem renamed {β : Type} (R S : β → Prop) (f : ∀ y, R y → S y)
    (a : Exists R) : Exists S :=
  a.elim fun y b => ⟨y, f y b⟩

theorem swapped {α : Type} (P Q : α → Prop) (f : ∀ x, Q x → P x)
    (a : ∃ x, Q x) : ∃ x, P x :=
  a.elim fun x hx => ⟨x, f x hx⟩

theorem changed {α : Type} (P Q : α → Prop) (_ : ∀ x, P x → Q x)
    (a : ∃ x, P x) : ∃ x, P x := a

theorem dropped {α : Type} (P _Q : α → Prop) (a : ∃ x, P x) : ∃ x, P x := a

-- Distinguish renaming from a change to any of the premises or the conclusion.
run_cmd do
  let env ← getEnv
  let read := fun n => do
    let some (.thmInfo th) := env.find? n | throwError "expected theorem {n}"
    let .ok st := Source.statement th.type | throwError "cannot translate {n}"
    pure st.goal
  let goal ← read ``Brouwser.Examples.transfer
  unless (← read ``renamed) == goal do throwError "binder names changed the target"
  unless (← read ``swapped) != goal do throwError "predicate order lost"
  let other ← read ``changed
  unless other != goal do throwError "conclusion lost"
  unless (← read ``dropped) != other do throwError "unused premise lost"

-- Nested introductions must still refer to the first argument and to D.
theorem nested {α : Type} (P : α → Prop) (x : α) (h : P x) :
    ∀ _y : α, ∃ z, P x ∧ P z :=
  fun _ => ⟨x, h, h⟩

theorem swapPair {α : Type} (P Q : α → Prop) (x : α) (h : P x ∧ Q x) : Q x ∧ P x :=
  ⟨h.2, h.1⟩

-- The older witness and its property are both needed under a second elimination.
theorem twice {α : Type} (P Q : α → Prop) (p : ∃ x, P x) (q : ∃ y, Q y) :
    ∃ x, ∃ y, P x ∧ Q y :=
  p.elim fun x hx => q.elim fun y hy => ⟨x, y, hx, hy⟩

-- A projection or an elimination may itself yield a function to apply.
theorem applyLeft {α : Type} (P Q : α → Prop) (x : α) (h : (P x → Q x) ∧ P x) : Q x :=
  h.1 h.2

theorem applyRight {α : Type} (P Q : α → Prop) (x : α) (hx : P x)
    (h : Q x ∧ ∀ y, P y → Q y) : Q x :=
  h.2 x hx

theorem applyElim {α : Type} (P Q : α → Prop) (x : α) (hx : P x) (h : ∃ y, Q y) : P x :=
  (h.elim fun _ _ => fun q => q) hx

#certify_theorem renamed using izf
#certify_theorem nested using izf
#certify_theorem swapPair using izf
#certify_theorem twice using izf
#certify_theorem applyLeft using izf
#certify_theorem applyRight using izf
#certify_theorem applyElim using izf

-- Falsity, negation, disjunction and biconditional.
theorem exFalso {α : Type} (P : α → Prop) (x : α) (h : False) : P x :=
  False.elim h

theorem exFalsoRec {α : Type} (P : α → Prop) (x : α) (h : False) : P x :=
  False.rec (fun _ => P x) h

theorem exFalsoApply {α : Type} (P Q : α → Prop) (x : α) (h : False) (hx : P x) : Q x :=
  (False.elim h : P x → Q x) hx

theorem useAbsurd {α : Type} (P Q : α → Prop) (x : α) (hp : P x) (hnp : ¬ P x) : Q x :=
  absurd hp hnp

theorem contrapose {α : Type} (P Q : α → Prop) (f : ∀ x, P x → Q x)
    (x : α) (hnq : ¬ Q x) : ¬ P x :=
  fun hp => hnq (f x hp)

theorem doubleNegIntro {α : Type} (P : α → Prop) (x : α) (h : P x) : ¬ ¬ P x :=
  fun hn => hn h

theorem orSwap {α : Type} (P Q : α → Prop) (x : α) (h : P x ∨ Q x) : Q x ∨ P x :=
  h.elim (fun hp => Or.inr hp) (fun hq => Or.inl hq)

theorem orElimPremises {α : Type} (P Q R : α → Prop) (x : α) (h : P x ∨ Q x)
    (l : P x → R x) (r : Q x → R x) : R x :=
  h.elim l r

theorem orElimApply {α : Type} (P Q R : α → Prop) (x : α) (h : P x ∨ Q x)
    (l : P x → Q x → R x) (r : Q x → Q x → R x) (hq : Q x) : R x :=
  (h.elim l r) hq

theorem orDistribute {α : Type} (P Q R : α → Prop) (x : α) (h : P x ∧ (Q x ∨ R x)) :
    (P x ∧ Q x) ∨ (P x ∧ R x) :=
  h.2.elim (fun hq => Or.inl ⟨h.1, hq⟩) (fun hr => Or.inr ⟨h.1, hr⟩)

theorem iffSymm {α : Type} (P Q : α → Prop) (x : α) (h : P x ↔ Q x) : Q x ↔ P x :=
  ⟨h.mpr, h.mp⟩

theorem iffApply {α : Type} (P Q : α → Prop) (x : α) (h : P x ↔ Q x) (hx : P x) : Q x :=
  h.mp hx

theorem iffRefl {α : Type} (P : α → Prop) (x : α) : P x ↔ P x :=
  Iff.rfl

-- Equality transport over the carrier.
theorem eqRefl {α : Type} (x : α) : x = x := rfl

theorem eqSymm {α : Type} (x y : α) (e : x = y) : y = x := e.symm

theorem eqTrans {α : Type} (x y z : α) (e1 : x = y) (e2 : y = z) : x = z := e1.trans e2

theorem eqSubstPred {α : Type} (P : α → Prop) (x y : α) (e : x = y) (h : P x) : P y :=
  Eq.subst e h

theorem eqSubstCompound {α : Type} (P Q : α → Prop) (x y : α)
    (e : x = y) (h : P x ∧ ¬ Q x) : P y ∧ ¬ Q y :=
  Eq.subst (motive := fun z => P z ∧ ¬ Q z) e h

theorem eqTriangle {α : Type} (P : α → Prop) (x y : α) (e : x = y) (h : P x) : P y :=
  e ▸ h

theorem eqTriangleApply {α : Type} (P Q : α → Prop) (x y : α)
    (e : x = y) (h : P x → Q x) (hy : P y) : Q y :=
  (e ▸ h) hy

theorem eqWitness {α : Type} (P : α → Prop) (h : ∃ x, P x) (y : α)
    (allEq : ∀ x, x = y) : P y :=
  h.elim fun x hx => allEq x ▸ hx

-- Quantified predicates and Separation.
theorem intersection {α : Type} (P Q : α → Prop) :
    ∃ R : α → Prop, ∀ x, R x ↔ P x ∧ Q x :=
  ⟨fun x => P x ∧ Q x, fun _ => Iff.rfl⟩

theorem unionPred {α : Type} (P Q : α → Prop) :
    ∃ R : α → Prop, ∀ x, R x ↔ P x ∨ Q x :=
  ⟨fun x => P x ∨ Q x, fun _ => Iff.rfl⟩

theorem singletonSubset {α : Type} (x : α) :
    ∃ Q : α → Prop, Q x ∧ ∀ y, Q y → y = x :=
  ⟨fun y => y = x, ⟨rfl, fun _ h => h⟩⟩

theorem restrictLeading {α : Type} (P : α → Prop) :
    ∃ Q : α → Prop, ∀ x, Q x ↔ P x :=
  ⟨P, fun _ => Iff.rfl⟩

theorem doubleComplement {α : Type} (P : α → Prop)
    (h : ∃ Q : α → Prop, ∀ x, Q x ↔ ¬ P x) :
    ∃ R : α → Prop, ∀ x, R x ↔ ¬ ¬ P x :=
  h.elim fun Q hQ =>
    ⟨fun x => ¬ Q x, fun x =>
      ⟨fun hnq hnp => hnq ((hQ x).mpr hnp), fun hnnp hq => hnnp ((hQ x).mp hq)⟩⟩

theorem reuseSubset {α : Type} (P : α → Prop)
    (h : ∃ Q : α → Prop, ∀ x, Q x → P x) :
    ∃ R : α → Prop, ∀ x, R x → P x :=
  h.elim fun Q hQ => ⟨Q, hQ⟩

theorem applyForallSubset {α : Type} (P : α → Prop)
    (h : ∀ Q : α → Prop, (∀ x, Q x → P x) → ∃ R : α → Prop, ∀ x, R x → P x)
    (Q : α → Prop) (hq : ∀ x, Q x → P x) :
    ∃ R : α → Prop, ∀ x, R x → P x :=
  h Q hq

theorem sepUnderExistential {α : Type} (P : α → Prop) (h : ∃ x, P x) :
    ∃ Q : α → Prop, ∃ x, Q x :=
  ⟨fun x => P x, h⟩

theorem sepUnderDisjunction {α : Type} (P Q : α → Prop) (x : α) (h : P x ∨ Q x) :
    ∃ R : α → Prop, R x ∨ Q x :=
  ⟨fun y => P y, h⟩

#certify_theorem exFalso using izf
#certify_theorem exFalsoRec using izf
#certify_theorem exFalsoApply using izf
#certify_theorem useAbsurd using izf
#certify_theorem contrapose using izf
#certify_theorem doubleNegIntro using izf
#certify_theorem orSwap using izf
#certify_theorem orElimPremises using izf
#certify_theorem orElimApply using izf
#certify_theorem orDistribute using izf
#certify_theorem iffSymm using izf
#certify_theorem iffApply using izf
#certify_theorem iffRefl using izf
#certify_theorem eqRefl using izf
#certify_theorem eqSymm using izf
#certify_theorem eqTrans using izf
#certify_theorem eqSubstPred using izf
#certify_theorem eqSubstCompound using izf
#certify_theorem eqTriangle using izf
#certify_theorem eqTriangleApply using izf
#certify_theorem eqWitness using izf
#certify_theorem intersection using izf
#certify_theorem unionPred using izf
#certify_theorem singletonSubset using izf
#certify_theorem restrictLeading using izf
#certify_theorem doubleComplement using izf
#certify_theorem applyForallSubset using izf
#certify_theorem sepUnderExistential using izf
#certify_theorem sepUnderDisjunction using izf

/--
info: Brouwser.IZF.Tests.reuseSubset (direct translation)
α ↦ D, P ↦ A
(∀ D, (∀ A, ((∃ x0, ((∀ x1, (x1 ∈ x0 → x1 ∈ D)) ∧ (∀ x1, (x1 ∈ D → (x1 ∈ x0 → x1 ∈ A))))) → (∃ x0, ((∀ x1, (x1 ∈ x0 → x1 ∈ D)) ∧ (∀ x1, (x1 ∈ D → (x1 ∈ x0 → x1 ∈ A))))))))
---
info: Brouwser.IZF.Tests.reuseSubset accepted logic=intuitionistic theory=izf
permitted axioms: Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Separation, Collection, Set Induction
axiom instances used: none
-/
#guard_msgs in
#certify_theorem reuseSubset using izf

/--
info: Brouwser.Examples.complement (direct translation)
α ↦ D, P ↦ A
(∀ D, (∀ A, (∃ x0, ((∀ x1, (x1 ∈ x0 → x1 ∈ D)) ∧ (∀ x1, (x1 ∈ D → ((x1 ∈ x0 → (x1 ∈ A → ⊥)) ∧ ((x1 ∈ A → ⊥) → x1 ∈ x0))))))))
---
info: Brouwser.Examples.complement accepted logic=intuitionistic theory=izf
permitted axioms: Extensionality, Empty Set, Pairing, Union, Powerset, Infinity, Separation, Collection, Set Induction
axiom instances used:
  Separation for z ∈ param0 → ⊥ [#0 ∈ #2 → ⊥]
-/
#guard_msgs in
#certify_theorem Brouwser.Examples.complement using izf

-- The directly translated complement proof must also fail under pure logic.
run_cmd do
  let some (.thmInfo th) := (← getEnv).find? ``Brouwser.Examples.complement
    | throwError "expected complement"
  let .ok st := Source.statement th.type | throwError "cannot translate complement statement"
  let .ok d := Source.proofTerm [] th.value | throwError "cannot translate complement proof"
  match check .logic st.goal d with
  | .error "set axiom in pure logic" => pure ()
  | .error msg => throwError "unexpected error: {msg}"
  | .ok _ => throwError "pure logic unexpectedly accepted translated complement proof"

-- Equality over Prop is outside the carrier-equality fragment.
theorem propEq {α : Type} (P Q : α → Prop) (x : α) (h : P x = Q x) : Q x = P x :=
  h.symm

/-- error: Brouwser.IZF.Tests.propEq (line 246, column 1): statement translation: unsupported equality domain: unsupported expression Prop -/
#guard_msgs in
#izf_statement propEq

-- Classical excluded middle translates as a first-order statement, but its proof is rejected.
theorem classicalEM {α : Type} (P : α → Prop) (x : α) : P x ∨ ¬ P x :=
  Classical.em (P x)

/--
info: Brouwser.IZF.Tests.classicalEM
α ↦ D, P ↦ A
(∀ D, (∀ A, (∀ x0, (x0 ∈ D → (x0 ∈ A ∨ (x0 ∈ A → ⊥))))))
{"all":{"body":{"all":{"body":{"all":{"body":{"imp":{"p":{"mem":{"i":0,"j":2}},"q":{"disj":{"p":{"mem":{"i":0,"j":1}},"q":{"imp":{"p":{"mem":{"i":0,"j":1}},"q":"bot"}}}}}}}}}}}}
-/
#guard_msgs in
#izf_statement classicalEM

/-- error: Brouwser.IZF.Tests.classicalEM (line 254, column 1): proof depends on axiom propext -/
#guard_msgs in
#certify_theorem classicalEM using izf

end Brouwser.IZF.Tests
