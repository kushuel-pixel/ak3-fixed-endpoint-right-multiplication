import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem base_0384 : ((allPartitions.drop 384).take 384).filter baseSlotPass = [[0,0,1,2,1,2,1,2],[0,0,1,2,1,3,1,3]] := by
  decide +kernel

theorem base_0768 : ((allPartitions.drop 768).take 384).filter baseSlotPass = [] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``base_0384,``base_0768] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
