import Transfer
import Brouwser.IZF.Translate
import Brouwser.IZF.Examples

/- The companion module. Transfer.lean does not know about Brouwser. -/
open Brouwser.IZF

#certify_theorem Brouwser.Examples.transfer using izf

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
