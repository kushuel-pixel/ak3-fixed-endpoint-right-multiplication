import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem turns_0 : ([[0,0,0,1,2,2,2,2],[0,0,0,1,2,3,2,3],[0,0,1,2,1,2,1,2],[0,0,1,2,1,3,1,3],[0,1,0,2,3,4,5,3]] : List (List Nat)).flatMap turnKeys31 = [([0,0,0,1,2,2,2,2],1,2,0),([0,0,0,1,2,2,2,2],2,0,1),([0,0,1,2,1,2,1,2],1,1,2),([0,0,1,2,1,2,1,2],2,2,0),([0,0,1,2,1,3,1,3],2,3,0),([0,1,0,2,3,4,5,3],0,5,3),([0,1,0,2,3,4,5,3],5,0,2)] := by
  decide +kernel

theorem turns_1 : ([[0,1,0,2,3,4,5,6],[0,1,1,0,1,1,2,2],[0,1,1,0,1,1,2,3],[0,1,1,2,3,2,4,3]] : List (List Nat)).flatMap turnKeys31 = [([0,1,0,2,3,4,5,6],0,1,3),([0,1,0,2,3,4,5,6],0,5,3),([0,1,0,2,3,4,5,6],1,3,5),([0,1,0,2,3,4,5,6],5,0,2),([0,1,1,0,1,1,2,2],0,2,1),([0,1,1,0,1,1,2,2],2,1,0)] := by
  decide +kernel

theorem turns_2 : ([[0,1,1,2,3,4,5,0],[0,1,2,0,1,2,2,0],[0,1,2,0,1,2,3,4],[0,1,2,3,2,3,4,5]] : List (List Nat)).flatMap turnKeys31 = [([0,1,1,2,3,4,5,0],0,5,3),([0,1,2,0,1,2,2,0],0,0,1),([0,1,2,0,1,2,2,0],2,2,0),([0,1,2,0,1,2,3,4],2,3,4),([0,1,2,0,1,2,3,4],3,2,0),([0,1,2,3,2,3,4,5],2,4,5),([0,1,2,3,2,3,4,5],4,2,3)] := by
  decide +kernel

theorem turns_3 : ([[0,1,2,3,2,4,5,3]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,2,4,5,3],1,0,5)] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``turns_0,``turns_1,``turns_2,``turns_3] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
