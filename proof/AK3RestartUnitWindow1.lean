import AK3RestartUnitModel

namespace AK3.RestartSlots
theorem checkedUnitFolds1 : ([[0,1,1,2,3,2,4,3],[0,1,1,2,3,4,5,0],[0,1,2,0,1,2,2,0],[0,1,2,0,1,2,3,4],[0,1,2,3,2,3,4,5],[0,1,2,3,2,4,5,3],[0,1,2,3,2,4,5,6],[0,1,2,3,3,4,0,3]] : List (List Nat)).all unitFoldCertificate = true := by
  decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``checkedUnitFolds1
  unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
