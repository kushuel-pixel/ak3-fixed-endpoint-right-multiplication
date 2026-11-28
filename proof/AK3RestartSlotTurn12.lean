import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem turns_12 : ([[0,1,2,3,4,5,6,7]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,5,6,7],0,1,4),([0,1,2,3,4,5,6,7],0,3,4),([0,1,2,3,4,5,6,7],0,6,4),([0,1,2,3,4,5,6,7],1,4,6),([0,1,2,3,4,5,6,7],2,3,5),([0,1,2,3,4,5,6,7],2,4,7),([0,1,2,3,4,5,6,7],2,5,0),([0,1,2,3,4,5,6,7],2,6,7),([0,1,2,3,4,5,6,7],3,7,1),([0,1,2,3,4,5,6,7],5,3,7),([0,1,2,3,4,5,6,7],5,6,2),([0,1,2,3,4,5,6,7],5,6,7),([0,1,2,3,4,5,6,7],6,2,3),([0,1,2,3,4,5,6,7],7,5,0)] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``turns_12] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
