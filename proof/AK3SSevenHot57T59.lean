import AK3SSevenHotWords
namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def hotReverse57 : List Move := [.m3]
def hotForward57 : List Move := [.m2]
theorem hot_stepR57 : wordStep .m3 hot57=hot58 := by
  apply Prod.ext
  · change FreeGroup.reduce (hot57.1++(FreeGroup.invRev hot57.2))=hot58.1
    refine seamCertificate (l:=[xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter]) (c:=[]) (r:=[yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,YLetter,YLetter,YLetter,XLetter]) ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · unfold FreeGroup.IsReduced
      decide +kernel
  · rfl
theorem hot_stepF57 : wordStep .m2 hot58=hot57 := by
  apply Prod.ext
  · change FreeGroup.reduce (hot58.1++hot58.2)=hot57.1
    refine seamCertificate (l:=[xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter]) (c:=[yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,YLetter,YLetter,YLetter,XLetter]) (r:=[]) ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · unfold FreeGroup.IsReduced
      decide +kernel
  · rfl

theorem hot_rev57 : wordRun hotReverse57 hot57=hot58 := hot_stepR57
theorem hot_fwd57 : wordRun hotForward57 hot58=hot57 := hot_stepF57
def hotReverse58 : List Move := [.m0]
def hotForward58 : List Move := [.m0]
theorem hot_stepR58 : wordStep .m0 hot58=hot59 := by
  rfl
theorem hot_stepF58 : wordStep .m0 hot59=hot58 := by
  rfl

theorem hot_rev58 : wordRun hotReverse58 hot58=hot59 := hot_stepR58
theorem hot_fwd58 : wordRun hotForward58 hot59=hot58 := hot_stepF58
open Lean in
run_cmd do
  for n in [``hot_rev57,``hot_fwd57,``hot_rev58,``hot_fwd58] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
