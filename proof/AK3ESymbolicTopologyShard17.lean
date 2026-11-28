import AK3ESymbolicTopology

namespace AK3.ESymbolic.Short

theorem exact_2_1 : ExactTopology 2 1 := by unfold ExactTopology; decide +kernel
theorem inverse_2_1 : InverseOK 2 1 := by unfold InverseOK; decide +kernel
theorem period_2_1 : PeriodOK 2 1 := by unfold PeriodOK; decide +kernel
theorem exact_2_2 : ExactTopology 2 2 := by unfold ExactTopology; decide +kernel
theorem inverse_2_2 : InverseOK 2 2 := by unfold InverseOK; decide +kernel
theorem period_2_2 : PeriodOK 2 2 := by unfold PeriodOK; decide +kernel
theorem exact_2_3 : ExactTopology 2 3 := by unfold ExactTopology; decide +kernel
theorem inverse_2_3 : InverseOK 2 3 := by unfold InverseOK; decide +kernel
theorem period_2_3 : PeriodOK 2 3 := by unfold PeriodOK; decide +kernel
theorem exact_2_4 : ExactTopology 2 4 := by unfold ExactTopology; decide +kernel
theorem inverse_2_4 : InverseOK 2 4 := by unfold InverseOK; decide +kernel
theorem period_2_4 : PeriodOK 2 4 := by unfold PeriodOK; decide +kernel

open Lean in
run_cmd do
  for d in [``exact_2_1,``inverse_2_1,``period_2_1,``exact_2_2,``inverse_2_2,``period_2_2,``exact_2_3,``inverse_2_3,``period_2_3,``exact_2_4,``inverse_2_4,``period_2_4] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
