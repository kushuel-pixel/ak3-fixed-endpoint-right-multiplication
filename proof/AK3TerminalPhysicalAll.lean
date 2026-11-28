import AK3TerminalFrontierAll

namespace AK3.Terminal.Frontier
open AK3.Terminal.Normalize (terminalB terminalB_exact literal_failure)
open AK3.Class31Route (S E3)
open AK3.RestartExit (D3 project xY)
open AK3.RawCN (COnly NOnly)
open Verify.AtomicSemantics (Move WordState wordRun evalState)

def rawItinerary : List Move := prefixRaw 16

def rawCut (i : ℕ) : WordState := wordRun (rawItinerary.take i) S

theorem rawItinerary_length : rawItinerary.length=62 := all_raw_ids.2

/-- All zero-based cut points, including the empty prefix and full route.
This is a list of physical original moves, not the 16 author macros. -/
theorem all_physical_gates :
    (List.range 63).all (fun i => !(terminalB (rawCut i)))=true := by decide +kernel

theorem physical_gate (i : ℕ) (hi : i≤62) : terminalB (rawCut i)=false := by
  have m : i∈List.range 63 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp all_physical_gates i m
  simpa using h

theorem no_literal_at_any_physical_cut (i : ℕ) (hi : i≤62)
    (cs ns : List Move) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (cs++ns) (rawCut i)≠E3 ∧ wordRun (cs++ns) (rawCut i)≠D3 :=
  literal_failure _ (physical_gate i hi) cs ns hc hn

theorem no_projected_at_any_physical_cut (i : ℕ) (hi : i≤62) (k : ℤ) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (cs++ns) (rawCut i)))=(1,xY k) := by
  intro h
  have p := (terminalB_exact _ k).2 h
  rw [physical_gate i hi] at p
  contradiction

open Lean in
run_cmd do
  for d in [``rawItinerary_length,``all_physical_gates,``physical_gate,
    ``no_literal_at_any_physical_cut,``no_projected_at_any_physical_cut] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
