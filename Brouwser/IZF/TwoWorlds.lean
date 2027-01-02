import Brouwser.IZF.Sound

/-! A two-world interpretation by well-founded trees. Each child has a
    persistent condition for being visible. Equality matches the visible
    children in both directions at this world and every later world. -/

namespace Brouwser.IZF.TwoWorlds

abbrev Next (s t : Bool) : Prop := s = true → t = true

structure Open where
  holds : Bool → Prop
  mono : ∀ {s t}, Next s t → holds s → holds t

def always : Open := ⟨fun _ => True, fun _ => id⟩

inductive Tree : Type 1 where
  | node (I : Type) (visible : I → Open) (child : I → Tree)

namespace Tree

def Index : Tree → Type
  | .node I _ _ => I

def view : (x : Tree) → x.Index → Open
  | .node _ vis _ => vis

def get : (x : Tree) → x.Index → Tree
  | .node _ _ child => child

def Same : Bool → Tree → Tree → Prop
  | s, .node I vis child, b => ∀ t, Next s t →
      (∀ i : I, (vis i).holds t →
        ∃ j, (b.view j).holds t ∧ Same t (child i) (b.get j)) ∧
      (∀ j, (b.view j).holds t →
        ∃ i : I, (vis i).holds t ∧ Same t (child i) (b.get j))

variable {s t : Bool} {a b c : Tree}

theorem matchesAt (a b : Tree) :
    Same s a b ↔ ∀ t, Next s t →
      (∀ i, (a.view i).holds t →
        ∃ j, (b.view j).holds t ∧ Same t (a.get i) (b.get j)) ∧
      (∀ j, (b.view j).holds t →
        ∃ i, (a.view i).holds t ∧ Same t (a.get i) (b.get j)) :=
  match a with
  | .node .. => Iff.rfl

theorem Same.mono (h : Next s t) (e : Same s a b) : Same t a b :=
  (matchesAt a b).mpr fun r k => (matchesAt a b).mp e r (k ∘ h)

theorem refl : ∀ {s : Bool} (a : Tree), Same s a a
  | _, .node _ _ child => fun t _ =>
    ⟨fun i hi => ⟨i, hi, refl (s := t) (child i)⟩,
     fun i hi => ⟨i, hi, refl (s := t) (child i)⟩⟩

theorem symm : ∀ {s : Bool} {a b : Tree}, Same s a b → Same s b a
  | _, .node _ _ child, b, e => (matchesAt b _).mpr fun t k =>
    ⟨fun j hj => ((e t k).2 j hj).elim fun i hi =>
       ⟨i, hi.1, symm (s := t) (a := child i) hi.2⟩,
     fun i hi => ((e t k).1 i hi).elim fun j hj =>
       ⟨j, hj.1, symm (s := t) (a := child i) hj.2⟩⟩

theorem trans : ∀ {s : Bool} {a b c : Tree}, Same s a b → Same s b c → Same s a c
  | _, .node _ _ child, b, c, e, f => fun t k =>
    let bc := (matchesAt b c).mp f t k
    ⟨fun i hi => ((e t k).1 i hi).elim fun j hj =>
       (bc.1 j hj.1).elim fun l hl =>
         ⟨l, hl.1, trans (s := t) (a := child i) hj.2 hl.2⟩,
     fun l hl => (bc.2 l hl).elim fun j hj =>
       ((e t k).2 j hj.1).elim fun i hi =>
         ⟨i, hi.1, trans (s := t) (a := child i) hi.2 hj.2⟩⟩

def Mem (s : Bool) (x a : Tree) : Prop :=
  ∃ i, (a.view i).holds s ∧ Same s x (a.get i)

theorem Mem.mono (h : Next s t) (m : Mem s a b) : Mem t a b :=
  m.elim fun i hi => ⟨i, (b.view i).mono h hi.1, Same.mono h hi.2⟩

theorem transport {x y : Tree} (p : Same s x y) (q : Same s a b)
    (m : Mem s x a) : Mem s y b :=
  m.elim fun i hi => (((matchesAt a b).mp q s id).1 i hi.1).elim fun j hj =>
    ⟨j, hj.1, trans (symm p) (trans hi.2 hj.2)⟩

end Tree

open Tree

def frame : Frame Bool Tree where
  next := Next
  refl := fun _ => id
  trans := fun h k => k ∘ h
  mem := Mem
  persist := Mem.mono
  eq := Same
  equiv := fun _ => ⟨Tree.refl, Tree.symm, Tree.trans⟩
  persistEq := Same.mono
  memCongr := fun h k => ⟨transport h k, transport (symm h) (symm k)⟩

def Valid (a : Axiom) : Prop := ∀ s v, Sat frame s v a.formula

variable {s : Bool} {a b x : Tree}

theorem ext (h : ∀ t, Next s t → ∀ u, Mem t u a ↔ Mem t u b) : Same s a b :=
  (matchesAt a b).mpr fun t ht =>
    ⟨fun i hi => (h t ht (a.get i)).mp ⟨i, hi, refl _⟩,
     fun j hj => ((h t ht (b.get j)).mpr ⟨j, hj, refl _⟩).elim fun i hi =>
       ⟨i, hi.1, symm hi.2⟩⟩

theorem extensionality : Valid .extensionality :=
  fun _ _ _ _ _ _ _ _ _ _ h => ext fun t ht u =>
    ⟨(h t ht u).1 t id, (h t ht u).2 t id⟩

def zero : Tree := .node Empty (fun _ => always) Empty.elim

theorem empty : Valid .empty :=
  fun _ _ => ⟨zero, fun _ _ _ _ _ h => h.elim fun i _ => Empty.elim i⟩

def pair (a b : Tree) : Tree := .node Bool (fun _ => always) (fun i => if i then b else a)

theorem mem_pair : Mem s x (pair a b) ↔ Same s x a ∨ Same s x b :=
  ⟨fun m => m.elim fun
      | false, h => Or.inl h.2
      | true, h => Or.inr h.2,
   fun h => h.elim (fun p => ⟨false, trivial, p⟩) (fun q => ⟨true, trivial, q⟩)⟩

theorem pairing : Valid .pairing :=
  fun _ _ _ _ a _ _ b => ⟨pair a b, fun _ _ _ =>
    ⟨fun _ _ => mem_pair.mp, fun _ _ => mem_pair.mpr⟩⟩

def Open.and (p q : Open) : Open :=
  ⟨fun t => p.holds t ∧ q.holds t, fun k h => ⟨p.mono k h.1, q.mono k h.2⟩⟩

def cut (a : Tree) (p : Tree → Open) : Tree :=
  .node a.Index (fun i => (a.view i).and (p (a.get i))) a.get

theorem mem_cut {p : Tree → Open} (congr : ∀ u, Same s x u → ((p x).holds s ↔ (p u).holds s)) :
    Mem s x (cut a p) ↔ Mem s x a ∧ (p x).holds s :=
  ⟨fun m => m.elim fun i hi =>
     ⟨⟨i, hi.1.1, hi.2⟩, (congr _ hi.2).mpr hi.1.2⟩,
   fun h => h.1.elim fun i hi => ⟨i, ⟨hi.1, (congr _ hi.2).mp h.2⟩, hi.2⟩⟩

/-- Combine syntactic renaming with pointwise equivalence at this world. -/
private theorem satRenEq (p : Formula) (s : Bool) {f : Nat → Nat} {v v' : Nat → Tree}
    (h : ∀ i, Same s (v (f i)) (v' i)) :
    Sat frame s v (p.ren f) ↔ Sat frame s v' p :=
  (satRen frame p s (f := f) (v' := fun i => v (f i)) (fun _ => rfl)).trans
    (satCongr frame p s h)

/-- Drop the extra binder b and replace the argument by an equivalent one. -/
theorem skip (p : Formula) (b : Tree) (v : Nat → Tree) {y : Tree} (h : Same s x y) :
    Sat frame s (extend x (extend b v)) (p.ren (liftRen Nat.succ)) ↔
      Sat frame s (extend y v) p :=
  satRenEq p s (f := liftRen Nat.succ) (fun | 0 => h | _+1 => refl _)

theorem separation (p : Formula) : Valid (.separation p) :=
  fun _ v _ _ a =>
    let test := fun u => Open.mk (fun t => Sat frame t (extend u (extend a v)) p)
      (fun h => Sat.mono (F := frame) h)
    let b := cut a test
    have law (t : Bool) (x : Tree) :
        Mem t x b ↔ Mem t x a ∧ Sat frame t (extend x (extend b (extend a v)))
          (p.ren (liftRen Nat.succ)) :=
      (mem_cut (p := test) (a := a) (s := t) (x := x) (fun _ h =>
        (skip p b (extend a v) (s := t) (x := x) (refl _)).symm.trans
          (skip p b (extend a v) h))).trans
        (and_congr Iff.rfl (skip p b (extend a v) (refl _)).symm)
    ⟨b, fun _ _ x => ⟨fun t _ => (law t x).mp, fun t _ => (law t x).mpr⟩⟩

def join (a : Tree) : Tree :=
  .node (Σ i, (a.get i).Index)
    (fun ij => (a.view ij.1).and ((a.get ij.1).view ij.2))
    (fun ij => (a.get ij.1).get ij.2)

theorem mem_join : Mem s x (join a) ↔ ∃ u, Mem s u a ∧ Mem s x u :=
  ⟨fun h => h.elim fun ij p =>
     ⟨a.get ij.1, ⟨ij.1, p.1.1, refl _⟩, ij.2, p.1.2, p.2⟩,
   fun h => h.elim fun _ hu => hu.1.elim fun i hi =>
     (transport (refl x) hi.2 hu.2).elim fun j hj =>
       ⟨⟨i, j⟩, ⟨hi.1, hj.1⟩, hj.2⟩⟩

theorem union : Valid .union :=
  fun _ _ _ _ a => ⟨join a, fun _ _ _ =>
    ⟨fun _ _ => mem_join.mp, fun _ _ => mem_join.mpr⟩⟩

/-- All assignments of persistent visibility conditions to a's indices form
    a small type. Intersect each assignment with a's original visibility. -/
def part (a : Tree) (p : a.Index → Open) : Tree :=
  .node a.Index (fun i => (a.view i).and (p i)) a.get

def power (a : Tree) : Tree := .node (a.Index → Open) (fun _ => always) (part a)

theorem mem_power : Mem s x (power a) ↔
    ∀ t, Next s t → ∀ u, Mem t u x → Mem t u a :=
  ⟨fun h _ ht u hu => h.elim fun _ hp =>
     (transport (refl u) (Same.mono ht hp.2) hu).elim fun i hi =>
       ⟨i, hi.1.1, hi.2⟩,
   fun sub =>
     let p := fun u => Open.mk (fun t => Mem t u x) (fun k => Mem.mono k)
     have eq : Same s x (cut a p) :=
       ext fun t ht u =>
         have law : Mem t u (cut a p) ↔ Mem t u a ∧ Mem t u x :=
           mem_cut (p := p) (fun _ h => ⟨transport h (refl x), transport (symm h) (refl x)⟩)
         ⟨fun m => law.mpr ⟨sub t ht u m, m⟩, fun m => (law.mp m).2⟩
     ⟨fun i => p (a.get i), trivial, eq⟩⟩

theorem powerset : Valid .powerset :=
  fun _ _ _ _ a => ⟨power a, fun _ _ _ =>
    ⟨fun _ _ m _ ht u r hr => mem_power.mp m r (hr ∘ ht) u,
     fun _ _ h => mem_power.mpr fun t ht u => h t ht u t id⟩⟩

def successor (a : Tree) : Tree :=
  .node (Option a.Index) (fun | none => always | some i => a.view i)
    (fun | none => a | some i => a.get i)

def numeral : Nat → Tree
  | 0 => zero
  | n+1 => successor (numeral n)

def naturals : Tree := .node Nat (fun _ => always) numeral

theorem mem_succ (h : Same s x a) :
    Mem s b (successor a) ↔ Mem s b x ∨ Same s b x :=
  ⟨fun m => m.elim fun
      | none, p => Or.inr (trans p.2 (symm h))
      | some i, p => Or.inl (transport (refl b) (symm h) ⟨i, p⟩),
   fun m => m.elim
     (fun m => (transport (refl b) h m).elim fun i p => ⟨some i, p⟩)
     (fun e => ⟨none, trivial, trans e h⟩)⟩

theorem infinity : Valid .infinity :=
  fun _ _ => ⟨naturals,
    ⟨zero, ⟨(0 : Nat), trivial, refl _⟩, fun _ _ _ _ _ h => h.elim fun i _ => Empty.elim i⟩,
    fun _ _ _ _ _ m => m.elim fun (i : Nat) hi =>
      ⟨numeral (i + 1), ⟨Nat.succ i, trivial, refl _⟩, fun _ ht _ =>
        ⟨fun _ hr => (mem_succ (Same.mono (hr ∘ ht) hi.2)).mp,
         fun _ hr => (mem_succ (Same.mono (hr ∘ ht) hi.2)).mpr⟩⟩⟩

/-- Prove the induction hypothesis for a visible child recursively, then use
    congruence to transport it to any representative of that child. -/
private theorem induct (p : Formula) (v : Nat → Tree)
    (step : ∀ t, Next s t → ∀ u, ∀ r, Next t r →
      Sat frame r (extend u v) (.all (.imp (.mem 0 1) (p.ren (liftRen Nat.succ)))) →
      Sat frame r (extend u v) p) :
    ∀ (u : Tree) (t : Bool), Next s t → Sat frame t (extend u v) p
  | .node _ _ child, t, ht =>
    step t ht _ t id fun _ hr _ _ hk m =>
      m.elim fun i hi => (skip p _ v hi.2).mpr
        (induct p v step (child i) _ (hk ∘ hr ∘ ht))

theorem induction (p : Formula) : Valid (.setInduction p) :=
  fun _ v _ _ step t ht u => induct p v step u t ht

/-- Metatheoretic selection for small families of trees. Only Collection
    needs this premise. It is never added to the object theory. -/
def Selection : Prop :=
  ∀ (I : Type) (R : I → Tree → Prop), (∀ i, ∃ y, R i y) → ∃ f : I → Tree, ∀ i, R i (f i)

theorem collection (choose : Selection) (p : Formula) : Valid (.collection p) :=
  fun _ v _ _ a s _ cover =>
    -- Include every future world since a child may first become visible later.
    let I := { k : Bool × a.Index // Next s k.1 ∧ (a.view k.2).holds k.1 }
    let R := fun (k : I) (y : Tree) =>
      Sat frame k.val.1 (extend y (extend (a.get k.val.2) (extend a v))) p
    have total (k : I) : ∃ y, R k y :=
      cover k.val.1 k.property.1 (a.get k.val.2) k.val.1 id
        ⟨k.val.2, k.property.2, refl _⟩
    (choose I R total).elim fun f hf =>
      let b := Tree.node I (fun _ => always) f
      ⟨b, fun _ ht x r hr m => m.elim fun i hi =>
        let k : I := ⟨(r, i), hr ∘ ht, hi.1⟩
        ⟨f k, ⟨k, trivial, refl _⟩,
          (satRenEq p r (f := liftRen (liftRen Nat.succ))
            (v := extend (f k) (extend x (extend b (extend a v))))
            (v' := extend (f k) (extend (a.get i) (extend a v)))
            (fun | 0 => refl _ | 1 => hi.2 | _+2 => refl _)).mpr (hf k)⟩⟩

theorem model (choose : Selection) : Models .izf frame
  | .extensionality, _ => extensionality
  | .empty, _ => empty
  | .pairing, _ => pairing
  | .union, _ => union
  | .powerset, _ => powerset
  | .infinity, _ => infinity
  | .separation p, _ => separation p
  | .collection p, _ => collection choose p
  | .setInduction p, _ => induction p
  | .weakContinuity _, h => nomatch h

/-- Both names denote the singleton of zero at the last world. Only the
    first name has a member at the root. -/
def now : Tree := .node Unit (fun _ => always) (fun _ => zero)
def later : Tree := .node Unit (fun _ => ⟨fun s => s = true, fun h => h⟩) (fun _ => zero)

theorem agree_later : Same true now later :=
  fun _ h => ⟨fun _ _ => ⟨(), h rfl, refl _⟩, fun _ _ => ⟨(), trivial, refl _⟩⟩

theorem differ_now : ¬ Same false now later :=
  fun h => ((h false id).1 () trivial).elim fun _ hj => Bool.noConfusion hj.1

def equalityEM : Formula := .all (.all (.disj (.eq 1 0) (.neg (.eq 1 0))))

/-- At the root the closed assertion of decidable equality fails, since
    equality of these two names can neither be proved nor refuted there. -/
theorem refute_em (v : Nat → Tree) : ¬ Sat frame false v equalityEM :=
  fun h => Or.elim (h false id now false id later) differ_now
    (fun neg => neg true (fun _ => rfl) agree_later)

theorem not_derivable (choose : Selection) : ¬ Derives .izf [] equalityEM :=
  fun d => refute_em (fun _ => zero)
    (Derives.sound (model choose) d false _ (fun _ h => nomatch h))

theorem no_certificate (choose : Selection) (d : Proof) :
    ¬ (check .izf equalityEM d).isOk :=
  fun ok => not_derivable choose (check_derives ok)

end Brouwser.IZF.TwoWorlds
