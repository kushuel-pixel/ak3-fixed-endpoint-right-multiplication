import AK3SSevenHigh0R0T26
import AK3SSevenHigh0R26T52
import AK3SSevenHigh0R52T78
import AK3SSevenHigh0R78T104
import AK3SSevenHigh0R104T130
import AK3SSevenHigh0R130T156
import AK3SSevenHigh0R156T182
import AK3SSevenHigh0R182T208
import AK3SSevenHigh1R0T26
import AK3SSevenHigh1R26T52
import AK3SSevenHigh1R52T78
import AK3SSevenHigh1R78T104
import AK3SSevenHigh1R104T130
import AK3SSevenHigh1R130T156
import AK3SSevenHigh1R156T182
import AK3SSevenHigh1R182T208
namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem exact_tile0 : List.finRange 208=(tile 208 0 26 (by decide)++tile 208 26 26 (by decide)++tile 208 52 26 (by decide)++tile 208 78 26 (by decide)++tile 208 104 26 (by decide)++tile 208 130 26 (by decide)++tile 208 156 26 (by decide)++tile 208 182 26 (by decide)) := by decide +kernel

theorem high_check0 : (List.finRange 208).all (plan0.checkAt high0 tiny0)=true := by
  rw [exact_tile0]
  simp only [List.all_append,high_0_0_26,high_0_26_52,high_0_52_78,high_0_78_104,high_0_104_130,high_0_130_156,high_0_156_182,high_0_182_208,Bool.true_and]

theorem high_degree_five0 (c : FiveCycle high0) : c.total≤30000 :=
  rank_sound plan0 high0 tiny0
    (fun v=>List.all_eq_true.mp high_check0 v (List.mem_finRange v))
    (fun d=>(tiny_degree_five0 d).trans (by decide)) c

/-- Degree five for a full graph once the calibration to the sparse
literal high table and ray cap are supplied. -/
theorem degree_five_after_calibration0 (G : TurnGraph (Fin 208))
    (ph : G.residue=high0.residue)
    (cap : ∀ u v w, (v,w)∈G.arcs u → w≤6642)
    (cover : ∀ u v w, (v,w)∈G.arcs u → 3432<w → (v,w)∈high0.arcs u)
    (C : FiveCycle G) : C.total≤30000 :=
  heavy_cover_sound G high0 ph cap cover high_degree_five0 C

private theorem exact_tile1 : List.finRange 208=(tile 208 0 26 (by decide)++tile 208 26 26 (by decide)++tile 208 52 26 (by decide)++tile 208 78 26 (by decide)++tile 208 104 26 (by decide)++tile 208 130 26 (by decide)++tile 208 156 26 (by decide)++tile 208 182 26 (by decide)) := by decide +kernel

theorem high_check1 : (List.finRange 208).all (plan1.checkAt high1 tiny1)=true := by
  rw [exact_tile1]
  simp only [List.all_append,high_1_0_26,high_1_26_52,high_1_52_78,high_1_78_104,high_1_104_130,high_1_130_156,high_1_156_182,high_1_182_208,Bool.true_and]

theorem high_degree_five1 (c : FiveCycle high1) : c.total≤30000 :=
  rank_sound plan1 high1 tiny1
    (fun v=>List.all_eq_true.mp high_check1 v (List.mem_finRange v))
    (fun d=>(tiny_degree_five1 d).trans (by decide)) c

/-- Degree five for a full graph once the calibration to the sparse
literal high table and ray cap are supplied. -/
theorem degree_five_after_calibration1 (G : TurnGraph (Fin 208))
    (ph : G.residue=high1.residue)
    (cap : ∀ u v w, (v,w)∈G.arcs u → w≤6642)
    (cover : ∀ u v w, (v,w)∈G.arcs u → 3432<w → (v,w)∈high1.arcs u)
    (C : FiveCycle G) : C.total≤30000 :=
  heavy_cover_sound G high1 ph cap cover high_degree_five1 C

open Lean in
run_cmd do
  for n in [``exact_high_edges0,``exact_high_edges1,``high_degree_five0,``high_degree_five1,
      ``degree_five_after_calibration0,``degree_five_after_calibration1] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
