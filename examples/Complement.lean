/- A source example for Brouwser. This file needs only the Lean 4 prelude. -/
namespace Brouwser.Examples

universe u

/-- Every unary predicate on a carrier has a complement predicate. -/
theorem complement {α : Type u} (P : α → Prop) :
    ∃ Q : α → Prop, ∀ x, Q x ↔ ¬ P x :=
  ⟨fun x => ¬ P x, fun _ => Iff.rfl⟩

end Brouwser.Examples
