import AK3ESymbolicTopology

namespace AK3.ESymbolic.Short

theorem exact_0_0 : ExactTopology 0 0 := by unfold ExactTopology; decide +kernel
theorem inverse_0_0 : InverseOK 0 0 := by unfold InverseOK; decide +kernel
theorem period_0_0 : PeriodOK 0 0 := by unfold PeriodOK; decide +kernel

open Lean in
run_cmd do
  for d in [``exact_0_0,``inverse_0_0,``period_0_0] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
