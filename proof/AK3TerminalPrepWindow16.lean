import AK3TerminalPrepFast
namespace AK3.Terminal.Frontier
theorem two_window16 : shortWindow 16 16 twoPrep = true := by decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``two_window16
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.Terminal.Frontier
