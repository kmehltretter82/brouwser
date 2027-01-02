/- The image of the whole carrier under an endofunction. -/
namespace Brouwser.Examples
universe u

theorem image {α : Type u} (f : α → α) :
    ∃ S : α → Prop, ∀ z, S z ↔ ∃ x, f x = z :=
  ⟨fun z => ∃ x, f x = z, fun _ => Iff.rfl⟩

end Brouwser.Examples
