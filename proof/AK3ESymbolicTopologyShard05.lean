import AK3ESymbolicTopology

namespace AK3.ESymbolic.Short

theorem exact_0_5 : ExactTopology 0 5 := by unfold ExactTopology; decide +kernel
theorem inverse_0_5 : InverseOK 0 5 := by unfold InverseOK; decide +kernel
theorem period_0_5 : PeriodOK 0 5 := by unfold PeriodOK; decide +kernel
theorem exact_0_6 : ExactTopology 0 6 := by unfold ExactTopology; decide +kernel
theorem inverse_0_6 : InverseOK 0 6 := by unfold InverseOK; decide +kernel
theorem period_0_6 : PeriodOK 0 6 := by unfold PeriodOK; decide +kernel
theorem exact_0_7 : ExactTopology 0 7 := by unfold ExactTopology; decide +kernel
theorem inverse_0_7 : InverseOK 0 7 := by unfold InverseOK; decide +kernel
theorem period_0_7 : PeriodOK 0 7 := by unfold PeriodOK; decide +kernel
theorem exact_1_0 : ExactTopology 1 0 := by unfold ExactTopology; decide +kernel
theorem inverse_1_0 : InverseOK 1 0 := by unfold InverseOK; decide +kernel
theorem period_1_0 : PeriodOK 1 0 := by unfold PeriodOK; decide +kernel

open Lean in
run_cmd do
  for d in [``exact_0_5,``inverse_0_5,``period_0_5,``exact_0_6,``inverse_0_6,``period_0_6,``exact_0_7,``inverse_0_7,``period_0_7,``exact_1_0,``inverse_1_0,``period_1_0] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
