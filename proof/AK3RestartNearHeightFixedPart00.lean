import AK3RestartNearHeightAffine

namespace AK3.RestartNearHeight
open AK3.RestartFine.Signatures (tuple)
theorem minus_neg : ∀ b c d e f : Fin 3, 5 ≤ mass (-1) (-1) (-1) 3 (tuple b c d e f) := by
  decide +kernel

open Lean in
run_cmd do
  for d in [``minus_neg] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
