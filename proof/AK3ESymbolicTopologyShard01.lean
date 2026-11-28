import AK3ESymbolicTopology

namespace AK3.ESymbolic.Short

theorem exact_0_1 : ExactTopology 0 1 := by unfold ExactTopology; decide +kernel
theorem inverse_0_1 : InverseOK 0 1 := by unfold InverseOK; decide +kernel
theorem period_0_1 : PeriodOK 0 1 := by unfold PeriodOK; decide +kernel
theorem exact_0_2 : ExactTopology 0 2 := by unfold ExactTopology; decide +kernel
theorem inverse_0_2 : InverseOK 0 2 := by unfold InverseOK; decide +kernel
theorem period_0_2 : PeriodOK 0 2 := by unfold PeriodOK; decide +kernel
theorem exact_0_3 : ExactTopology 0 3 := by unfold ExactTopology; decide +kernel
theorem inverse_0_3 : InverseOK 0 3 := by unfold InverseOK; decide +kernel
theorem period_0_3 : PeriodOK 0 3 := by unfold PeriodOK; decide +kernel
theorem exact_0_4 : ExactTopology 0 4 := by unfold ExactTopology; decide +kernel
theorem inverse_0_4 : InverseOK 0 4 := by unfold InverseOK; decide +kernel
theorem period_0_4 : PeriodOK 0 4 := by unfold PeriodOK; decide +kernel

open Lean in
run_cmd do
  for d in [``exact_0_1,``inverse_0_1,``period_0_1,``exact_0_2,``inverse_0_2,``period_0_2,``exact_0_3,``inverse_0_3,``period_0_3,``exact_0_4,``inverse_0_4,``period_0_4] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
