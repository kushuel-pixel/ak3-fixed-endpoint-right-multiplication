import AK3SSevenCurvRay

namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem ray_control_0 : allRayWeights (2,0,false) (2,12,false)=some [-30, 526, 1057, 1639, 2194, 3336, 3307, 3863, 5004, 5560, 6116, 6642] := by decide +kernel
theorem ray_control_1 : allRayWeights (2,1,false) (2,11,false)=some [-555, -585, 891, 2224, 1861, 2417, 3891, 2751, 3307, 4641, 5338, 6642, 6642] := by decide +kernel
theorem ray_control_2 : allRayWeights (5,14,false) (2,2,true)=some [2330, 1270, 636, 1621, 1905, 3810, 2257, 2892, 5716, 5081, 5715, 6415, 6638, 6638] := by decide +kernel
theorem ray_control_3 : allRayWeights (5,13,false) (2,11,false)=some [443, 492, 1127, 2538, 3173, 3808, 4442, 4299, 4934, 6347, 6550, 6633, 6632] := by decide +kernel
theorem ray_control_4 : allRayWeights (0,0,true) (0,0,false)=some [] := by decide +kernel
theorem ray_control_5 : allRayWeights (0,1,true) (0,1,false)=some [] := by decide +kernel
open Lean in
run_cmd do
  for n in [``ray_control_0,``ray_control_1,``ray_control_2,``ray_control_3,``ray_control_4,``ray_control_5] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
