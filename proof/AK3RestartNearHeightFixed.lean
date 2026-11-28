import AK3RestartNearHeightFixedPart00
import AK3RestartNearHeightFixedPart01
import AK3RestartNearHeightFixedPart02
import AK3RestartNearHeightFixedPart03
import AK3RestartNearHeightFixedPart04
import AK3RestartNearHeightFixedPart05
import AK3RestartNearHeightFixedPart06
import AK3RestartNearHeightFixedPart07

namespace AK3.RestartNearHeight
open AK3.RestartFine.Signatures (tuple)
theorem plus_negthree (b c d e f : Fin 4) : 5 ≤ mass 1 (-3) (-3) 4 (tuple b c d e f) := by
  fin_cases b
  · exact plus_negthree_first0 c d e f
  · exact plus_negthree_first1 c d e f
  · exact plus_negthree_first2 c d e f
  · exact plus_negthree_first3 c d e f

open Lean in
run_cmd do
  for d in [``minus_neg, ``minus_two, ``plus_one, ``plus_two, ``plus_negthree_first0, ``plus_negthree_first1, ``plus_negthree_first2, ``plus_negthree_first3, ``plus_negthree] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
