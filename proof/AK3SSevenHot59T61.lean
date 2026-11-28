import AK3SSevenHotWords
namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def hotReverse59 : List Move := [.m1]
def hotForward59 : List Move := [.m1]
theorem hot_stepR59 : wordStep .m1 hot59=hot60 := by
  rfl
theorem hot_stepF59 : wordStep .m1 hot60=hot59 := by
  rfl

theorem hot_rev59 : wordRun hotReverse59 hot59=hot60 := hot_stepR59
theorem hot_fwd59 : wordRun hotForward59 hot60=hot59 := hot_stepF59
def hotReverse60 : List Move := [.m5]
def hotForward60 : List Move := [.m4]
theorem hot_stepR60 : wordStep .m5 hot60=hot61 := by
  apply Prod.ext
  · rfl
  · change FreeGroup.reduce (hot60.2++(FreeGroup.invRev hot60.1))=hot61.2
    refine seamCertificate (l:=[yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,YLetter,YLetter,YLetter]) (c:=[XLetter]) (r:=[xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,YLetter,YLetter,YLetter,XLetter]) ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · unfold FreeGroup.IsReduced
      decide +kernel
theorem hot_stepF60 : wordStep .m4 hot61=hot60 := by
  apply Prod.ext
  · rfl
  · change FreeGroup.reduce (hot61.2++hot61.1)=hot60.2
    refine seamCertificate (l:=[yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,YLetter,YLetter,YLetter]) (c:=[xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,YLetter,YLetter,YLetter,XLetter]) (r:=[XLetter]) ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · unfold FreeGroup.IsReduced
      decide +kernel

theorem hot_rev60 : wordRun hotReverse60 hot60=hot61 := hot_stepR60
theorem hot_fwd60 : wordRun hotForward60 hot61=hot60 := hot_stepF60
open Lean in
run_cmd do
  for n in [``hot_rev59,``hot_fwd59,``hot_rev60,``hot_fwd60] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
