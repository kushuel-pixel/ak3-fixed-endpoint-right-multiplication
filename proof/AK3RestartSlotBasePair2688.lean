import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem base_2688 : ((allPartitions.drop 2688).take 384).filter baseSlotPass = [] := by
  decide +kernel

theorem base_3072 : ((allPartitions.drop 3072).take 384).filter baseSlotPass = [] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``base_2688,``base_3072] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
