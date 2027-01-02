import BrouwserTests.Complement
import Brouwser.IZF.Translate

/- A hand-written companion to Complement.lean.
   D is the carrier and membership in A represents P on D.
   The complement predicate is represented by a subset B of D
   formed by Separation, with no assumption that D is inhabited. -/
namespace Brouwser.Examples
open Brouwser.IZF

-- Under ∀ D, ∀ A, ∃ B the variables from index zero are B, A, D.
private def subsetD : Formula :=
  .all (.imp (.mem 0 1) (.mem 0 3))

private def complementProp : Formula :=
  .all (.imp (.mem 0 3) (.iff (.mem 0 1) (.neg (.mem 0 2))))

def complementGoal : Formula :=
  .all (.all (.ex (.conj subsetD complementProp)))

def complementProof : Proof :=
  -- Apply Separation to D with the predicate z ∉ A. Inside the separation
  -- schema, variable 0 is z, 1 is the domain set, 2 is A and 3 is D.
  let sepEx := Proof.allE 1 (.ax (.separation (.neg (.mem 0 2))))
  let goal := Formula.ex (.conj subsetD complementProp)
  -- Inside the branch, variables are B, A, D and hypothesis 0 is the
  -- separation equivalence ∀ z, z ∈ B ↔ z ∈ D ∧ z ∉ A.
  let subProof := Proof.allI (.impI (.mem 0 1)
    (.andL (.impE (.andL (.allE 0 (.hyp 1))) (.hyp 0))))
  let forward := Proof.impI (.mem 0 1)
    (.andR (.impE (.andL (.allE 0 (.hyp 2))) (.hyp 0)))
  let backward := Proof.impI (.neg (.mem 0 2))
    (.impE (.andR (.allE 0 (.hyp 2))) (.andI (.hyp 1) (.hyp 0)))
  let propProof := Proof.allI (.impI (.mem 0 3) (.andI forward backward))
  -- Template under y, B, A, D: replace B by y.
  let subsetTpl := Formula.all (.imp (.mem 0 1) (.mem 0 4))
  let propTpl := Formula.all (.imp (.mem 0 4) (.iff (.mem 0 1) (.neg (.mem 0 3))))
  let branch := Proof.exI (.conj subsetTpl propTpl) 0 (.andI subProof propProof)
  .allI (.allI (.exE goal sepEx branch))

def complementCertificate : Certificate := (complementGoal, complementProof)

#certify_theorem complement using izf from complementCertificate
#certify_theorem complement using izf

/-- The derivation checks under IZF. -/
theorem complementDerivation : Derives .izf [] complementGoal :=
  check_derives (d := complementProof) rfl

/-- Pure logic rejects the same proof because it uses Separation. -/
private def complementRejectedInLogic : Except String Unit :=
  match check .logic complementGoal complementProof with
  | .error "set axiom in pure logic" => .ok ()
  | .error msg => .error s!"unexpected error: {msg}"
  | .ok _ => .error "pure logic unexpectedly accepted complementProof"

#eval IO.ofExcept complementRejectedInLogic

end Brouwser.Examples
