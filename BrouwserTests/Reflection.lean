import Brouwser
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! A limitation of frames with rigid equality. These results concern models,
    independently of what the syntactic checker can derive. -/
namespace Brouwser.IZF.Tests

universe u w
variable {W : Type w} {M : Type u} {F : Frame W M} {t : Theory}
variable {s r : W} {v : Nat → M} {p : Formula}

/-- Equality reflects back along accessibility. This holds for fixed identity. -/
def Rigid (F : Frame W M) : Prop :=
  ∀ {s r x y}, F.next s r → F.eq r x y → F.eq s x y

/-- With rigid equality, truth at an accessible world reflects back
to the starting world. The proof uses Pairing, Separation and Extensionality. -/
theorem reflectSat (rigid : Rigid F) (model : Models t F)
    (pair : t.allows .pairing = true)
    (sep : ∀ q, t.allows (.separation q) = true)
    (ext : t.allows .extensionality = true)
    (h : F.next s r) (hp : Sat F r v p) : Sat F s v p :=
  let x := v 0
  let here := F.refl s
  let there := F.refl r
  -- Pick a nonempty set A at s and form B = {z ∈ A | p}.
  Exists.elim (model .pairing pair s v s here x s here x) fun a ha =>
  Exists.elim (model (.separation p.shift.shift) (sep _) s v s here a) fun b hb =>
  have mem : F.mem s x a := (ha s here x).2 s here (Or.inl ((F.equiv s).refl x))
  have cut (k : W) (y : M) :
      Sat F k (extend y (extend b (extend a v))) (p.shift.shift.ren (liftRen Nat.succ)) ↔
      Sat F k v p :=
    (satRen F p.shift.shift k (f := liftRen Nat.succ)
      (v := extend y (extend b (extend a v))) (v' := extend y (extend a v))
      (fun | 0 => rfl | _+1 => rfl)).trans
        ((satShift p.shift y).trans (satShift p a))
  -- At r and above, p holds, so B has precisely the members of A.
  have eq : F.eq r b a :=
    model .extensionality ext r v r there b r there a r there fun _ hrk y =>
      ⟨fun l hkl e =>
        ((hb l (F.trans h (F.trans hrk hkl)) y).1 l (F.refl l) e).1,
       fun l hkl e =>
        (hb l (F.trans h (F.trans hrk hkl)) y).2 l (F.refl l)
          ⟨e, (cut l y).mpr (Sat.mono (F.trans hrk hkl) hp)⟩⟩
  -- Only this step uses rigidity.
  have memB : F.mem s x b := (F.memCongr ((F.equiv s).refl x) (rigid h eq)).mpr mem
  (cut s x).mp ((hb s here x).1 s here memB).2

/-- With classical reasoning explicitly assumed in the metatheory, both
set-theoretic modes validate every instance of excluded middle. No assumption
of classical logic is needed for reflectSat itself. -/
theorem semanticEM (rigid : Rigid F) (em : ∀ a : Prop, a ∨ ¬ a)
    (model : Models .izf F ∨ Models .izfBrouwer F)
    (s : W) (v : Nat → M) (p : Formula) :
    Sat F s v (.disj p p.neg) :=
  Or.elim (em (Sat F s v p)) Or.inl fun hn =>
    Or.inr fun _ h hp =>
      hn (model.elim
        (fun m => reflectSat rigid m rfl (fun _ => rfl) rfl h hp)
        (fun m => reflectSat rigid m rfl (fun _ => rfl) rfl h hp))

-- Even semanticEM takes its classical premise explicitly.
run_cmd do
  for n in [``reflectSat, ``semanticEM] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Quot.sound].contains a do
        throwError "unexpected axiom {a} in {n}"

end Brouwser.IZF.Tests
