import AK3SSevenHotWords
namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def hotReverse45 : List Move := [.m1]
def hotForward45 : List Move := [.m1]
theorem hot_stepR45 : wordStep .m1 cut45=hot46 := by
  rfl
theorem hot_stepF45 : wordStep .m1 hot46=cut45 := by
  rfl

theorem hot_rev45 : wordRun hotReverse45 cut45=hot46 := hot_stepR45
theorem hot_fwd45 : wordRun hotForward45 hot46=cut45 := hot_stepF45
def hotReverse46 : List Move := [.m13]
def hotForward46 : List Move := [.m12]
theorem hot_stepR46 : wordStep .m13 hot46=hot47 := by
  apply Prod.ext
  · rfl
  · change wordConj YLetter hot46.2=hot47.2
    refine conjugationCertificate (t:=[yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) ?_ ?_
    · refine seamCertificate (l:=[]) (c:=[YLetter]) (r:=[yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
    · refine seamCertificate (l:=[yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) (c:=[YLetter]) (r:=[]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
theorem hot_stepF46 : wordStep .m12 hot47=hot46 := by
  apply Prod.ext
  · rfl
  · change wordConj yLetter hot47.2=hot46.2
    refine conjugationCertificate (t:=[yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) ?_ ?_
    · refine seamCertificate (l:=[yLetter]) (c:=[]) (r:=[yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel
    · refine seamCertificate (l:=[yLetter,yLetter,yLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,xLetter,YLetter,YLetter,YLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,XLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,yLetter,yLetter,XLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,xLetter,yLetter,XLetter,yLetter,yLetter,yLetter,XLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,xLetter,YLetter,XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter]) (c:=[]) (r:=[YLetter]) ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · unfold FreeGroup.IsReduced
        decide +kernel

theorem hot_rev46 : wordRun hotReverse46 hot46=hot47 := hot_stepR46
theorem hot_fwd46 : wordRun hotForward46 hot47=hot46 := hot_stepF46
open Lean in
run_cmd do
  for n in [``hot_rev45,``hot_fwd45,``hot_rev46,``hot_fwd46] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
