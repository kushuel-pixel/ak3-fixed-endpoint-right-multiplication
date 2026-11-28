import AK3ESymbolicTopology

namespace AK3.ESymbolic.Short

theorem exact_1_5 : ExactTopology 1 5 := by unfold ExactTopology; decide +kernel
theorem inverse_1_5 : InverseOK 1 5 := by unfold InverseOK; decide +kernel
theorem period_1_5 : PeriodOK 1 5 := by unfold PeriodOK; decide +kernel
theorem exact_1_6 : ExactTopology 1 6 := by unfold ExactTopology; decide +kernel
theorem inverse_1_6 : InverseOK 1 6 := by unfold InverseOK; decide +kernel
theorem period_1_6 : PeriodOK 1 6 := by unfold PeriodOK; decide +kernel
theorem exact_1_7 : ExactTopology 1 7 := by unfold ExactTopology; decide +kernel
theorem inverse_1_7 : InverseOK 1 7 := by unfold InverseOK; decide +kernel
theorem period_1_7 : PeriodOK 1 7 := by unfold PeriodOK; decide +kernel
theorem exact_2_0 : ExactTopology 2 0 := by unfold ExactTopology; decide +kernel
theorem inverse_2_0 : InverseOK 2 0 := by unfold InverseOK; decide +kernel
theorem period_2_0 : PeriodOK 2 0 := by unfold PeriodOK; decide +kernel

open Lean in
run_cmd do
  for d in [``exact_1_5,``inverse_1_5,``period_1_5,``exact_1_6,``inverse_1_6,``period_1_6,``exact_1_7,``inverse_1_7,``period_1_7,``exact_2_0,``inverse_2_0,``period_2_0] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
