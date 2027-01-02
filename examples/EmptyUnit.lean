/- Empty eliminates into falsity. Unit has exactly one element. -/
namespace Brouwser.Examples

theorem emptyElim (x : Empty) : False := Empty.elim x

theorem unitUnique : ∃ a : Unit, ∀ b : Unit, b = a :=
  ⟨(), fun _ => rfl⟩

end Brouwser.Examples
