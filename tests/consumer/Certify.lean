import Transfer
import Brouwser.IZF.Command
import Brouwser.IZF.Examples

/- The companion module. Transfer.lean does not know about Brouwser. -/
open Brouwser.IZF

example {α : Type} (P Q : α → Prop) (step : ∀ x, P x → Q x) (h : ∃ x, P x) : ∃ x, Q x :=
  Brouwser.Examples.transfer P Q step h

def plain : Certificate := (Examples.outside, Examples.outsideProof)
def continuity : Certificate := Examples.finiteInput

#certify plain using izf
#certify continuity using izf with brouwer

/-- error: weak continuity requires izf with brouwer -/
#guard_msgs in
#certify continuity using izf

/-- Replay a document as if it had been read from a file. -/
def replay (t : Theory) (doc : Lean.Json) : Except String Unit := do
  discard <| checkDocument t continuity.1 (← Lean.Json.parse doc.compress)

def honest : Lean.Json := document .izfBrouwer continuity.1 continuity.2
def relabeled : Lean.Json := honest.setObjVal! "theory" "izf"

#eval IO.ofExcept (replay .izfBrouwer honest)

/-- error: malformed certificate or wrong theory -/
#guard_msgs in
#eval IO.ofExcept (replay .izf honest)

/-- error: weak continuity requires izf with brouwer -/
#guard_msgs in
#eval IO.ofExcept (replay .izf relabeled)
