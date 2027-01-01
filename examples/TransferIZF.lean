import BrouwserTests.Transfer
import Brouwser.IZF.Translate

/- A hand-written companion to Transfer.lean.
   D is the carrier. On D, membership in A and B represents P and Q.
   There is no assumption that D is inhabited. -/
namespace Brouwser.Examples
open Brouwser.IZF

-- Inside each quantifier over x the variables are x, B, A, D.
private def step : Formula :=
  .all (.imp (.mem 0 3) (.imp (.mem 0 2) (.mem 0 1)))

private def source : Formula := .ex (.conj (.mem 0 3) (.mem 0 2))
private def target : Formula := .ex (.conj (.mem 0 3) (.mem 0 1))

def transferGoal : Formula :=
  .all (.all (.all (.imp step (.imp source target))))

def transferProof : Proof :=
  -- Open the first existential. Hypotheses are the pair of membership
  -- proofs, the original existential and the universally quantified step.
  let inD := Proof.andL (.hyp 0)
  let inA := Proof.andR (.hyp 0)
  let inB := Proof.impE (.impE (.allE 0 (.hyp 2)) inD) inA
  -- The existential template sees y, x, B, A, D. Use x for y.
  let branch := Proof.exI (.conj (.mem 0 4) (.mem 0 2)) 0 (.andI inD inB)
  .allI (.allI (.allI (.impI step (.impI source (.exE target (.hyp 0) branch)))))

def transferCertificate : Certificate := (transferGoal, transferProof)

#certify_theorem transfer using izf from transferCertificate
#certify_theorem transfer using izf

/-- In fact the derivation needs no set axioms. -/
theorem transferDerivation : Derives .logic [] transferGoal :=
  check_derives (d := transferProof) rfl

end Brouwser.Examples
