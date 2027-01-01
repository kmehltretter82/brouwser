import BrouwserTests.Transfer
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

end Brouwser.IZF.Tests
