import AK3SSevenHotWords
namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
def hotReverse53 : List Move := [.m0]
def hotForward53 : List Move := [.m0]
theorem hot_stepR53 : wordStep .m0 hot53=hot54 := by
  rfl
theorem hot_stepF53 : wordStep .m0 hot54=hot53 := by
  rfl

theorem hot_rev53 : wordRun hotReverse53 hot53=hot54 := hot_stepR53
theorem hot_fwd53 : wordRun hotForward53 hot54=hot53 := hot_stepF53
def hotReverse54 : List Move := [.m1]
def hotForward54 : List Move := [.m1]
theorem hot_stepR54 : wordStep .m1 hot54=hot55 := by
  rfl
theorem hot_stepF54 : wordStep .m1 hot55=hot54 := by
  rfl

theorem hot_rev54 : wordRun hotReverse54 hot54=hot55 := hot_stepR54
theorem hot_fwd54 : wordRun hotForward54 hot55=hot54 := hot_stepF54
open Lean in
run_cmd do
  for n in [``hot_rev53,``hot_fwd53,``hot_rev54,``hot_fwd54] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
