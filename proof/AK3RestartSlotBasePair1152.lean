import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem base_1152 : ((allPartitions.drop 1152).take 384).filter baseSlotPass = [] := by
  decide +kernel

theorem base_1536 : ((allPartitions.drop 1536).take 384).filter baseSlotPass = [[0,1,0,2,3,4,5,3],[0,1,0,2,3,4,5,6],[0,1,1,0,1,1,2,2],[0,1,1,0,1,1,2,3]] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``base_1152,``base_1536] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
