import AK3SSevenFiveTiny0R0T10
import AK3SSevenFiveTiny0R10T20
import AK3SSevenFiveTiny0R20T30
import AK3SSevenFiveTiny0R30T38
import AK3SSevenFiveTiny1R0T10
import AK3SSevenFiveTiny1R10T20
import AK3SSevenFiveTiny1R20T30
import AK3SSevenFiveTiny1R30T40
import AK3SSevenFiveTiny1R40T50
import AK3SSevenFiveTiny1R50T58
namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem finish_tiles0 : List.finRange 38=(tile 38 0 10 (by decide)++tile 38 10 10 (by decide)++tile 38 20 10 (by decide)++tile 38 30 8 (by decide)) := by decide +kernel

theorem every_small0 : (List.finRange 38).all (safe5At tiny0 tinyBound0)=true := by
  rw [finish_tiles0]
  simp only [List.all_append,small_0_0_10,small_0_10_20,small_0_20_30,small_0_30_38,Bool.true_and]

theorem tiny_degree_five0 (c : FiveCycle tiny0) : c.total≤29870 :=
  safe5_sound tiny0 tinyBound0 c (List.all_eq_true.mp every_small0 _ (List.mem_finRange _))

theorem finish_tiles1 : List.finRange 58=(tile 58 0 10 (by decide)++tile 58 10 10 (by decide)++tile 58 20 10 (by decide)++tile 58 30 10 (by decide)++tile 58 40 10 (by decide)++tile 58 50 8 (by decide)) := by decide +kernel

theorem every_small1 : (List.finRange 58).all (safe5At tiny1 tinyBound1)=true := by
  rw [finish_tiles1]
  simp only [List.all_append,small_1_0_10,small_1_10_20,small_1_20_30,small_1_30_40,small_1_40_50,small_1_50_58,Bool.true_and]

theorem tiny_degree_five1 (c : FiveCycle tiny1) : c.total≤29875 :=
  safe5_sound tiny1 tinyBound1 c (List.all_eq_true.mp every_small1 _ (List.mem_finRange _))

open Lean in
run_cmd do
  for n in [``tiny_degree_five0,``tiny_degree_five1,``upper_negative0,``upper_negative1,
      ``tiny_size0,``tiny_size1] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
