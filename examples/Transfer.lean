/- A source example for Brouwser. This file needs only the Lean 4 prelude. -/
namespace Brouwser.Examples

universe u

/-- Reuse the witness for P to establish Q. -/
theorem transfer {α : Type u} (P Q : α → Prop)
    (step : ∀ x, P x → Q x) (h : ∃ x, P x) : ∃ x, Q x :=
  h.elim fun x hx => ⟨x, step x hx⟩

end Brouwser.Examples
