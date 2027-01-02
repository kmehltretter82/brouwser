import Brouwser.IZF.TwoWorlds
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace Brouwser.IZF.TwoWorlds.Tests

-- State the rejected formula independently. A change to the quantifier
-- order or a comparison of a variable with itself must break this test.
example (choose : Selection) :
    ¬ Derives .izf [] (.all (.all (.disj (.eq 1 0) (.imp (.eq 1 0) .bot)))) :=
  not_derivable choose

-- Exercise the semantic theorem on a closed, accepted proof of reflexivity.
example (choose : Selection) (s : Bool) (v : Nat → Tree) :
    Sat frame s v (.all (.eq 0 0)) :=
  check_sound (t := .izf) (d := .allI (.eqRefl 0)) rfl (model choose) s v

-- Keep selection explicit, including in the corollary for the executable checker.
run_cmd do
  for n in [``Sat.mono, ``satCongr, ``check_sound, ``model, ``refute_em, ``no_certificate] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} in {n}"

end Brouwser.IZF.TwoWorlds.Tests
