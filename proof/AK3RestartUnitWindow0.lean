import AK3RestartUnitModel

namespace AK3.RestartSlots
theorem checkedUnitFolds0 : ([[0,0,0,1,2,2,2,2],[0,0,0,1,2,3,2,3],[0,0,1,2,1,2,1,2],[0,0,1,2,1,3,1,3],[0,1,0,2,3,4,5,3],[0,1,0,2,3,4,5,6],[0,1,1,0,1,1,2,2],[0,1,1,0,1,1,2,3]] : List (List Nat)).all unitFoldCertificate = true := by
  decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``checkedUnitFolds0
  unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
