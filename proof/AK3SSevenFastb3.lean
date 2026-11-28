import AK3SSevenFastParts

namespace AK3.SSeven
open Verify.AtomicSemantics
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem fastb3_0 : fastRun partb0 (3,[]) = (3,[(0,4),(1,1)]) := by decide +kernel
theorem fastb3_1 : fastRun partb1 (3,[(0,4),(1,1)]) = (0,[(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_2 : fastRun partb2 (0,[(1,1),(0,1),(1,3),(0,4),(1,1)]) = (5,[(0,2),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_3 : fastRun partb3 (5,[(0,2),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (2,[(0,1),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_4 : fastRun partb4 (2,[(0,1),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (2,[(1,1),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_5 : fastRun partb5 (2,[(1,1),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (6,[(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_6 : fastRun partb6 (6,[(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (2,[(1,3),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_7 : fastRun partb7 (2,[(1,3),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (3,[(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_8 : fastRun partb8 (3,[(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (0,[(0,2),(1,2),(0,3),(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_9 : fastRun partb9 (0,[(0,2),(1,2),(0,3),(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (5,[(0,1),(1,1),(0,2),(1,4),(0,3),(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_10 : fastRun partb10 (5,[(0,1),(1,1),(0,2),(1,4),(0,3),(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (3,[(0,1),(1,2),(0,3),(1,1),(0,2),(1,4),(0,3),(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fastb3_11 : fastRun partb11 (3,[(0,1),(1,2),(0,3),(1,1),(0,2),(1,4),(0,3),(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) = (3,[(0,2),(1,2),(0,3),(1,1),(0,2),(1,4),(0,3),(1,1),(0,2),(1,1),(0,3),(1,4),(0,2),(1,3),(0,3),(1,3),(0,3),(1,1),(0,1),(1,3),(0,4),(1,1)]) := by decide +kernel
theorem fast_b_3 : fastRead bWord 3=(3,basedRow 3) := by
  rw [fastRead,b_pieces]
  simp only [fast_append,fastb3_0,fastb3_1,fastb3_2,fastb3_3,fastb3_4,fastb3_5,fastb3_6,fastb3_7,fastb3_8,fastb3_9,fastb3_10,fastb3_11]
  all_goals rfl
open Lean in
run_cmd do
  for n in [``fast_b_3] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
