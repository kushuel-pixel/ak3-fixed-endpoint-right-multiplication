import AK3ESymbolicTopology

namespace AK3.ESymbolic.Short

theorem exact_2_5 : ExactTopology 2 5 := by unfold ExactTopology; decide +kernel
theorem inverse_2_5 : InverseOK 2 5 := by unfold InverseOK; decide +kernel
theorem period_2_5 : PeriodOK 2 5 := by unfold PeriodOK; decide +kernel
theorem exact_2_6 : ExactTopology 2 6 := by unfold ExactTopology; decide +kernel
theorem inverse_2_6 : InverseOK 2 6 := by unfold InverseOK; decide +kernel
theorem period_2_6 : PeriodOK 2 6 := by unfold PeriodOK; decide +kernel
theorem exact_2_7 : ExactTopology 2 7 := by unfold ExactTopology; decide +kernel
theorem inverse_2_7 : InverseOK 2 7 := by unfold InverseOK; decide +kernel
theorem period_2_7 : PeriodOK 2 7 := by unfold PeriodOK; decide +kernel

open Lean in
run_cmd do
  for d in [``exact_2_5,``inverse_2_5,``period_2_5,``exact_2_6,``inverse_2_6,``period_2_6,``exact_2_7,``inverse_2_7,``period_2_7] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
