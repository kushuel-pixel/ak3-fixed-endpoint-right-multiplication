import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem base_3456 : ((allPartitions.drop 3456).take 384).filter baseSlotPass = [[0,1,2,3,2,3,4,5],[0,1,2,3,2,4,5,3],[0,1,2,3,2,4,5,6]] := by
  decide +kernel

theorem base_3840 : (allPartitions.drop 3840).filter baseSlotPass = [[0,1,2,3,3,4,0,3],[0,1,2,3,4,1,2,4],[0,1,2,3,4,1,2,5],[0,1,2,3,4,3,5,6],[0,1,2,3,4,5,2,0],[0,1,2,3,4,5,2,6],[0,1,2,3,4,5,5,3],[0,1,2,3,4,5,6,3],[0,1,2,3,4,5,6,4],[0,1,2,3,4,5,6,7]] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``base_3456,``base_3840] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
