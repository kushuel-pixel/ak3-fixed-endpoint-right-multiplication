import AK3SSevenGeneration
import AK3SSevenControls
import AK3SSevenFastb0
import AK3SSevenFastb1
import AK3SSevenFastb2
import AK3SSevenFastb3
import AK3SSevenFastb4
import AK3SSevenFastb5
import AK3SSevenFastb6
import AK3SSevenFastA0

namespace AK3.SSeven
open Verify.AtomicSemantics FreeGroup MulOpposite

theorem sheet_cases (i : Sheet) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by
  fin_cases i <;> decide +kernel

theorem b_fast (i : Sheet) : fastRead bWord i=(i,basedRow i) := by
  rcases sheet_cases i with E|E|E|E|E|E|E
  · subst i
    exact fast_b_0
  · subst i
    exact fast_b_1
  · subst i
    exact fast_b_2
  · subst i
    exact fast_b_3
  · subst i
    exact fast_b_4
  · subst i
    exact fast_b_5
  · subst i
    exact fast_b_6
open Lean in
run_cmd do
  for n in [``b_fast] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
