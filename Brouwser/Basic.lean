/- Copied from lean2zfc e464305, Lean2ZFC/Basic.lean. Changes: names, unused helper removed.
   Do not edit. See docs/UPSTREAM.md. -/
/-!
De Bruijn renaming under a binder.
-/

namespace Brouwser

/-- Lift an index renaming under one binder: index `0` (the freshly bound variable)
stays fixed, index `n+1` is renamed via `f n` and shifted by one. -/
def liftRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1

end Brouwser
