import AK3RestartSlotChecker
namespace AK3.RestartSlots

theorem turns_4 : ([[0,1,2,3,2,4,5,6],[0,1,2,3,3,4,0,3]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,2,4,5,6],0,1,2),([0,1,2,3,2,4,5,6],0,5,2),([0,1,2,3,2,4,5,6],3,6,1),([0,1,2,3,2,4,5,6],5,2,3),([0,1,2,3,3,4,0,3],1,4,0)] := by
  decide +kernel

theorem turns_5 : ([[0,1,2,3,4,1,2,4],[0,1,2,3,4,1,2,5]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,1,2,4],3,4,1),([0,1,2,3,4,1,2,5],3,5,1),([0,1,2,3,4,1,2,5],5,1,0)] := by
  decide +kernel

theorem turns_6 : ([[0,1,2,3,4,3,5,6]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,3,5,6],2,3,0),([0,1,2,3,4,3,5,6],2,5,6),([0,1,2,3,4,3,5,6],5,2,3)] := by
  decide +kernel

theorem turns_7 : ([[0,1,2,3,4,5,2,0]] : List (List Nat)).flatMap turnKeys31 = [([0,1,2,3,4,5,2,0],0,3,4),([0,1,2,3,4,5,2,0],3,0,1)] := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``turns_4,``turns_5,``turns_6,``turns_7] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
