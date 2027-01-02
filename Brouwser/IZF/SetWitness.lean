import Brouwser.IZF.Check

/-! Construct a bounded subset with the same defining law in each case.
    D is at index d in the caller's context. The predicate sees z, then
    the caller's variables. No assumption that D is inhabited is needed. -/

namespace Brouwser.IZF.Source.SetWitness

/-- Under S and then z, assert z ∈ S ↔ z ∈ D ∧ φ(z). -/
def law (d : Nat) (phi : Formula) : Formula :=
  .all (.iff (.mem 0 1) (.conj (.mem 0 (d + 2)) (phi.ren (liftRen Nat.succ))))

def separate (d : Nat) (phi : Formula) : Proof :=
  .allE d (.ax (.separation (phi.ren (liftRen Nat.succ))))

/-- From z = x and x ∈ D derive z ∈ D. -/
private def transport (z d : Nat) (eq bound : Proof) : Proof :=
  let symm := Proof.eqSubst (.eq 0 (z + 1)) eq (.eqRefl z)
  .eqSubst (.mem 0 (d + 1)) symm bound

/-- Pair x with itself. The supplied bound is x ∈ D under the two new hypotheses. -/
def singleton (d x : Nat) (bound : Proof) : Proof :=
  let body := law d (.eq 0 (x + 1))
  -- z,S,... under the membership premise, then the Pairing equivalence.
  let pair := Proof.allE 0 (.hyp 1)
  let eq := Proof.orE (.impE (.andL pair) (.hyp 0)) (.hyp 0) (.hyp 0)
  let forward := Proof.impI (.mem 0 1) (.andI (transport 0 (d + 2) eq bound) eq)
  let backward := Proof.impI (.conj (.mem 0 (d + 2)) (.eq 0 (x + 2)))
    (.impE (.andR pair) (.orL (.eq 0 (x + 2)) (.andR (.hyp 0))))
  .exE (.ex body) (.allE x (.allE x (.ax .pairing)))
    (.exI (body.ren (liftRen Nat.succ)) 0 (.allI (.andI forward backward)))

/-- Under z, the range predicate ∃ x ∈ D, (x,z) ∈ f. -/
def rangePred (d f : Nat) : Formula :=
  .ex (.conj (.mem 0 (d + 2)) (Brouwer.value (f + 2) 0 1))

/-- Collect the unique outputs of the graph, then separate out just the
    range. Collection alone permits extra members in its bounding set B. -/
def image (d f : Nat) (graph : Proof) : Proof :=
  let phi := rangePred d f
  let body := law d phi
  -- The Collection relation sees y,x,A,... and matches the totality
  -- conjunct of Brouwer.sequence after specializing A to D.
  let unique := Formula.all (.imp (Brouwer.value (f + 4) 2 0) (.eq 0 1))
  let rel := Formula.conj (.mem 0 2) (.conj (Brouwer.value (f + 3) 1 0) unique)
  let cover := Proof.impE (.allE d (.ax (.collection rel))) (.andR graph)
  let bounded := Formula.conj (.mem 0 (d + 1)) phi
  -- Under B, separate by z ∈ D ∧ φ(z), skipping A and B in the schema.
  let cut := Proof.allE 0 (.ax (.separation (bounded.ren (liftRen (· + 2)))))
  -- z,S,B,... under either premise. The next hypotheses are cut and cover.
  let sep := Proof.allE 0 (.hyp 1)
  let forward := Proof.impI (.mem 0 1) (.andR (.impE (.andL sep) (.hyp 0)))
  -- Given a preimage x for z, take its collected output y ∈ B.
  -- In y,x,z,S,B,... uniqueness gives z = y, hence z ∈ B.
  let outputs := Proof.impE (.allE 0 (.hyp 3)) (.andL (.hyp 0))
  let one := Proof.andR (.andR (.andR (.hyp 0)))
  let eq := Proof.impE (.allE 2 one) (.andR (.hyp 1))
  let inB := Proof.exE (.mem 0 2) (.andR (.hyp 0))
    (.exE (.mem 1 3) outputs (transport 2 4 eq (.andL (.hyp 0))))
  let skipTwo := liftRen (fun i => i + 2)
  let backward := Proof.impI (bounded.ren skipTwo)
    (.impE (.andR sep) (.andI inB (.hyp 0)))
  .exE (.ex body) cover (.exE (.ex (body.ren (liftRen Nat.succ))) cut
    (.exI (body.ren skipTwo) 0 (.allI (.andI forward backward))))

end Brouwser.IZF.Source.SetWitness
