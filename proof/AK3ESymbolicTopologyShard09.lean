import AK3ESymbolicTopology

namespace AK3.ESymbolic.Short

theorem exact_1_1 : ExactTopology 1 1 := by unfold ExactTopology; decide +kernel
theorem inverse_1_1 : InverseOK 1 1 := by unfold InverseOK; decide +kernel
theorem period_1_1 : PeriodOK 1 1 := by unfold PeriodOK; decide +kernel
theorem exact_1_2 : ExactTopology 1 2 := by unfold ExactTopology; decide +kernel
theorem inverse_1_2 : InverseOK 1 2 := by unfold InverseOK; decide +kernel
theorem period_1_2 : PeriodOK 1 2 := by unfold PeriodOK; decide +kernel
theorem exact_1_3 : ExactTopology 1 3 := by unfold ExactTopology; decide +kernel
theorem inverse_1_3 : InverseOK 1 3 := by unfold InverseOK; decide +kernel
theorem period_1_3 : PeriodOK 1 3 := by unfold PeriodOK; decide +kernel
theorem exact_1_4 : ExactTopology 1 4 := by unfold ExactTopology; decide +kernel
theorem inverse_1_4 : InverseOK 1 4 := by unfold InverseOK; decide +kernel
theorem period_1_4 : PeriodOK 1 4 := by unfold PeriodOK; decide +kernel

open Lean in
run_cmd do
  for d in [``exact_1_1,``inverse_1_1,``period_1_1,``exact_1_2,``inverse_1_2,``period_1_2,``exact_1_3,``inverse_1_3,``period_1_3,``exact_1_4,``inverse_1_4,``period_1_4] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
