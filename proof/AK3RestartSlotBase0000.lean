import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem base_0000 : (allPartitions.take 384).filter baseSlotPass = [[0,0,0,1,2,2,2,2],[0,0,0,1,2,3,2,3]] := by
  decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``base_0000
  unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
