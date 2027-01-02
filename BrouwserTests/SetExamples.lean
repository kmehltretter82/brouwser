import BrouwserTests.Graphs
import BrouwserTests.Singleton
import BrouwserTests.Image
import BrouwserTests.EmptyUnit
import Brouwser.IZF.Translate

namespace Brouwser.IZF.Tests
open Lean

-- Write the expected targets separately from the type and proof translators.
-- In both subset examples the variables are z,S,parameter,D.
private def subset : Formula := .all (.imp (.mem 0 1) (.mem 0 3))

private def singletonGoal : Formula :=
  let law := Formula.all (.imp (.mem 0 3) (.iff (.mem 0 1) (.eq 0 2)))
  .all (.all (.imp (.mem 0 1) (.ex (.conj subset law))))

private def imageGoal : Formula :=
  -- Under x,z,S,f,D, the pair in f must be (x,z).
  let preimage := Formula.ex (.conj (.mem 0 4)
    (.ex (.conj (.mem 0 4) (Brouwer.orderedPair 0 1 2))))
  let law := Formula.all (.imp (.mem 0 3) (.iff (.mem 0 1) preimage))
  .all (.all (.imp (Brouwer.sequence 0 1) (.ex (.conj subset law))))

private def emptyGoal : Formula :=
  let empty := Formula.all (.imp (.mem 0 1) .bot)
  .ex (.conj empty empty)

private def unitGoal : Formula :=
  let point := Formula.ex (.conj (.all (.neg (.mem 0 1))) (.all (.iff (.mem 0 2) (.eq 0 1))))
  let unique := Formula.ex (.conj (.mem 0 1) (.all (.imp (.mem 0 2) (.eq 0 1))))
  .ex (.conj point unique)

-- With x,y,z introduced from left to right, the graph has index 3.
private def onGraph (p : Formula) : Formula :=
  .all (.all (.imp (Brouwer.sequence 0 1) p))

private def three (p : Formula) : Formula :=
  onGraph (.all (.imp (.mem 0 2) (.all (.imp (.mem 0 3) (.all (.imp (.mem 0 4) p))))))

private def totalGoal : Formula :=
  onGraph (.all (.imp (.mem 0 2) (.ex (.conj (.mem 0 3) (Brouwer.value 2 1 0)))))

private def uniqueGoal : Formula :=
  three (.imp (Brouwer.value 3 2 1) (.imp (Brouwer.value 3 2 0) (.eq 1 0)))

private def transportGoal : Formula :=
  three (.imp (.eq 2 1) (.imp (Brouwer.value 3 2 0) (Brouwer.value 3 1 0)))

private def preimageGoal : Formula :=
  onGraph (.all (.imp (.mem 0 2) (.all (.imp (.mem 0 3)
    (.imp (Brouwer.value 2 1 0) (.ex (.conj (.mem 0 4) (Brouwer.value 3 0 1))))))))

-- Exercise a graph under other parameters, an element and a premise, and
-- the singleton introduction rule inside a witness branch.
theorem shiftedImage {α : Type} (f : α → α) (P : α → Prop) (a : α) (_ : P a) :
    ∃ S : α → Prop, ∀ z, S z ↔ ∃ x, f x = z :=
  ⟨fun z => ∃ x, f x = z, fun _ => Iff.rfl⟩

theorem singletonOfWitness {α : Type} (P : α → Prop) (h : ∃ a, P a) :
    ∃ S : α → Prop, ∃ a, S a ∧ P a :=
  h.elim fun a ha => ⟨fun z => z = a, a, rfl, ha⟩

theorem unitPair (a b : Unit) : a = b ∧ b = a := ⟨rfl, rfl⟩

run_cmd do
  let cases : List (Name × Option Formula × List String) :=
    [(``Brouwser.Examples.singleton, some singletonGoal, ["Pairing"]),
     (``Brouwser.Examples.image, some imageGoal, ["Collection", "Separation"]),
     (``Brouwser.Examples.emptyElim, some emptyGoal, ["Empty Set"]),
     (``Brouwser.Examples.unitUnique, some unitGoal, ["Empty Set", "Pairing"]),
     (``Brouwser.Examples.graphTotal, some totalGoal, []),
     (``Brouwser.Examples.graphUnique, some uniqueGoal, []),
     (``Brouwser.Examples.graphTransport, some transportGoal, []),
     (``Brouwser.Examples.graphPreimage, some preimageGoal, []),
     (``shiftedImage, none, ["Collection", "Separation"]),
     (``singletonOfWitness, none, ["Pairing"]),
     (``unitPair, none, ["Empty Set", "Pairing"])]
  for (name, expected, labels) in cases do
    let some (.thmInfo th) := (← getEnv).find? name | throwError "expected theorem {name}"
    let .ok st := Source.statement th.type | throwError "unsupported statement {name}"
    if let some target := expected then
      unless st.goal == target do throwError "unexpected target for {name}"
    let candidate := st.construct?.getD (Source.proofTerm [] th.value)
    match candidate with
    | .error msg => throwError "{name}: {msg}"
    | .ok d =>
      unless d.axioms.map Axiom.label == labels do throwError "unexpected axioms for {name}"
      if let .error msg := check .izf st.goal d then throwError "{name}: {msg}"
      unless (check .logic st.goal d).isOk == labels.isEmpty do
        throwError "wrong pure logic verdict for {name}"

end Brouwser.IZF.Tests
