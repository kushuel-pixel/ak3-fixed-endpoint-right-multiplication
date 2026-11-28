import AK3RestartUnitModel

namespace AK3.RestartSlots
theorem checkedUnitFolds2 : ([[0,1,2,3,4,1,2,4],[0,1,2,3,4,1,2,5],[0,1,2,3,4,3,5,6],[0,1,2,3,4,5,2,0],[0,1,2,3,4,5,2,6],[0,1,2,3,4,5,5,3],[0,1,2,3,4,5,6,3],[0,1,2,3,4,5,6,4],[0,1,2,3,4,5,6,7]] : List (List Nat)).all unitFoldCertificate = true := by
  decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``checkedUnitFolds2
  unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
