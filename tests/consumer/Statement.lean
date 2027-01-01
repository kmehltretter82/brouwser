import Brouwser

/- The logical core alone is enough to state and check a theorem. -/
open Brouwser.IZF

/-- ∀ A, ∃ x, x = A. Use A itself. -/
theorem someEqual : Derives .logic [] (.all (.ex (.eq 0 1))) :=
  check_derives (d := .allI (.exI (.eq 0 1) 0 (.eqRefl 0))) rfl
