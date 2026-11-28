import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem base_1920 : ((allPartitions.drop 1920).take 384).filter baseSlotPass = [[0,1,1,2,3,2,4,3],[0,1,1,2,3,4,5,0]] := by
  decide +kernel

theorem base_2304 : ((allPartitions.drop 2304).take 384).filter baseSlotPass = [[0,1,2,0,1,2,2,0],[0,1,2,0,1,2,3,4]] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``base_1920,``base_2304] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
