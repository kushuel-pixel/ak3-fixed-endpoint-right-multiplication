import AK3SSevenHotWords
namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def hotReverse49 : List Move := [.m10]
def hotForward49 : List Move := [.m11]
theorem hot_stepR49 : wordStep .m10 hot49=hot50 := by
  apply Prod.ext
  · rfl
  · change wordConj xLetter hot49.2=hot50.2
    refine conjugationCertificate (t:=[xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter]) ?_ ?_
    · refine seamCertificate (l:=[xLetter]) (c:=[]) (r:=[xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
    · refine seamCertificate (l:=[xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter]) (c:=[]) (r:=[XLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
theorem hot_stepF49 : wordStep .m11 hot50=hot49 := by
  apply Prod.ext
  · rfl
  · change wordConj XLetter hot50.2=hot49.2
    refine conjugationCertificate (t:=[xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter]) ?_ ?_
    · refine seamCertificate (l:=[]) (c:=[XLetter]) (r:=[xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
    · refine seamCertificate (l:=[xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter]) (c:=[XLetter]) (r:=[]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel

theorem hot_rev49 : wordRun hotReverse49 hot49=hot50 := hot_stepR49
theorem hot_fwd49 : wordRun hotForward49 hot50=hot49 := hot_stepF49
def hotReverse50 : List Move := [.m6]
def hotForward50 : List Move := [.m7]
theorem hot_stepR50 : wordStep .m6 hot50=hot51 := by
  apply Prod.ext
  · change wordConj xLetter hot50.1=hot51.1
    refine conjugationCertificate (t:=[xLetter,yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter]) ?_ ?_
    · refine seamCertificate (l:=[xLetter]) (c:=[]) (r:=[yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
    · refine seamCertificate (l:=[xLetter,yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) (c:=[xLetter]) (r:=[]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
  · rfl
theorem hot_stepF50 : wordStep .m7 hot51=hot50 := by
  apply Prod.ext
  · change wordConj XLetter hot51.1=hot50.1
    refine conjugationCertificate (t:=[yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) ?_ ?_
    · refine seamCertificate (l:=[]) (c:=[XLetter]) (r:=[yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
    · refine seamCertificate (l:=[yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) (c:=[]) (r:=[xLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
  · rfl

theorem hot_rev50 : wordRun hotReverse50 hot50=hot51 := hot_stepR50
theorem hot_fwd50 : wordRun hotForward50 hot51=hot50 := hot_stepF50
open Lean in
run_cmd do
  for n in [``hot_rev49,``hot_fwd49,``hot_rev50,``hot_fwd50] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
