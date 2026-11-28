import AK3SSevenLastB

namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def hotReverse61 : List Move := [.m1]
def hotForward61 : List Move := [.m1]
theorem hot_rev61 : wordRun hotReverse61 hot61=inputPair := by
  apply Prod.ext
  · exact last_first_repr.trans last_aWord.symm
  · change FreeGroup.invRev hot61.2=bWord
    have B := last_second_repr.trans last_bWord.symm
    exact (congrArg FreeGroup.invRev B).trans FreeGroup.invRev_invRev

theorem hot_fwd61 : wordRun hotForward61 inputPair=hot61 :=
  Prod.ext (last_aWord.trans last_first_repr.symm) (last_bWord.trans last_second_repr.symm)

open Lean in
run_cmd do
  for n in [``hot_rev61,``hot_fwd61] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
