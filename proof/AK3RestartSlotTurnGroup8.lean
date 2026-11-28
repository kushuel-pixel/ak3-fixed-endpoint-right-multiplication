import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem turns_8 : ([[0,1,2,3,4,5,2,6]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,5,2,6],0,3,4),([0,1,2,3,4,5,2,6],3,6,1),([0,1,2,3,4,5,2,6],6,1,5)] := by
  decide +kernel

theorem turns_9 : ([[0,1,2,3,4,5,5,3]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,5,5,3],1,4,5)] := by
  decide +kernel

theorem turns_10 : ([[0,1,2,3,4,5,6,3]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,5,6,3],0,1,4),([0,1,2,3,4,5,6,3],1,0,6)] := by
  decide +kernel

theorem turns_11 : ([[0,1,2,3,4,5,6,4]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,5,6,4],0,3,4),([0,1,2,3,4,5,6,4],2,3,5),([0,1,2,3,4,5,6,4],3,4,1),([0,1,2,3,4,5,6,4],5,1,2),([0,1,2,3,4,5,6,4],5,6,2)] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``turns_8,``turns_9,``turns_10,``turns_11] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
