/- A singleton predicate over an arbitrary carrier. -/
namespace Brouwser.Examples
universe u

theorem singleton {α : Type u} (a : α) :
    ∃ S : α → Prop, ∀ z, S z ↔ z = a :=
  ⟨fun z => z = a, fun _ => Iff.rfl⟩

end Brouwser.Examples
