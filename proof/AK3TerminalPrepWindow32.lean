import AK3TerminalPrepFast
namespace AK3.Terminal.Frontier
theorem two_window32 : shortWindow 32 16 twoPrep = true := by decide +kernel

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``two_window32
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.Terminal.Frontier
