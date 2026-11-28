import AK3SSevenHotWords
namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def hotReverse51 : List Move := [.m0]
def hotForward51 : List Move := [.m0]
theorem hot_stepR51 : wordStep .m0 hot51=hot52 := by
  rfl
theorem hot_stepF51 : wordStep .m0 hot52=hot51 := by
  rfl

theorem hot_rev51 : wordRun hotReverse51 hot51=hot52 := hot_stepR51
theorem hot_fwd51 : wordRun hotForward51 hot52=hot51 := hot_stepF51
def hotReverse52 : List Move := [.m3]
def hotForward52 : List Move := [.m2]
theorem hot_stepR52 : wordStep .m3 hot52=hot53 := by
  apply Prod.ext
  · change FreeGroup.reduce (hot52.1++(FreeGroup.invRev hot52.2))=hot53.1
    refine seamCertificate (l:=[yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter]) (c:=[YLetter,YLetter,YLetter,XLetter]) (r:=[XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter]) ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · unfold FreeGroup.IsReduced
      decide +kernel
  · rfl
theorem hot_stepF52 : wordStep .m2 hot53=hot52 := by
  apply Prod.ext
  · change FreeGroup.reduce (hot53.1++hot53.2)=hot52.1
    refine seamCertificate (l:=[yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter]) (c:=[XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter]) (r:=[YLetter,YLetter,YLetter,XLetter]) ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · unfold FreeGroup.IsReduced
      decide +kernel
  · rfl

theorem hot_rev52 : wordRun hotReverse52 hot52=hot53 := hot_stepR52
theorem hot_fwd52 : wordRun hotForward52 hot53=hot52 := hot_stepF52
open Lean in
run_cmd do
  for n in [``hot_rev51,``hot_fwd51,``hot_rev52,``hot_fwd52] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
