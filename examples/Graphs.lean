/- Totality, single-valuedness, transport and a witness for range membership.
   These theorems use only the assumptions about the function. -/
namespace Brouwser.Examples
universe u

theorem graphTotal {α : Type u} (f : α → α) (x : α) : ∃ y, f x = y :=
  ⟨f x, rfl⟩

theorem graphUnique {α : Type u} (f : α → α) (x y z : α)
    (hy : f x = y) (hz : f x = z) : y = z :=
  hy.symm.trans hz

theorem graphTransport {α : Type u} (f : α → α) (x y z : α)
    (h : x = y) (hx : f x = z) : f y = z :=
  Eq.subst (motive := fun t => f t = z) h hx

theorem graphPreimage {α : Type u} (f : α → α) (x y : α) (h : f x = y) :
    ∃ z, f z = y :=
  ⟨x, h⟩

end Brouwser.Examples
