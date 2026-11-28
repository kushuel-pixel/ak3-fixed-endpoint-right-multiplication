import AK3RestartNearHeightAffine

namespace AK3.RestartNearHeight
open AK3.RestartFine.Signatures (tuple)
theorem plus_negthree_first1 : ∀ c d e f : Fin 4,
    5 ≤ mass 1 (-3) (-3) 4 (tuple (1 : Fin 4) c d e f) := by
  decide +kernel

open Lean in
run_cmd do
  for d in [``plus_negthree_first1] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
