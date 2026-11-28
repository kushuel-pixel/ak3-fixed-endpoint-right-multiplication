import AK3TerminalFrontierScreen

namespace AK3.Terminal.Frontier
open AK3.Terminal.Normalize (terminalB literal_failure terminalB_exact)
open AK3.Class31Route (E3)
open AK3.RestartExit (D3 project xY)
open AK3.RawCN (COnly NOnly)
open Verify.AtomicSemantics (Move wordRun evalState)

theorem all_boundaries_gate :
    (List.range 17).all (fun i => !(terminalB (actual i)))=true := by decide +kernel

theorem gate_le_16 (i : ℕ) (hi : i≤16) : terminalB (actual i)=false := by
  have m : i∈List.range 17 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp all_boundaries_gate i m
  simpa using h

theorem no_literal_at_any_boundary (i : ℕ) (hi : i≤16)
    (cs ns : List Move) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (cs++ns) (actual i)≠E3 ∧ wordRun (cs++ns) (actual i)≠D3 :=
  literal_failure _ (gate_le_16 i hi) cs ns hc hn

theorem no_projected_at_any_boundary (i : ℕ) (hi : i≤16) (k : ℤ) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (cs++ns) (actual i)))=(1,xY k) := by
  intro h
  have p := (terminalB_exact _ k).2 h
  rw [gate_le_16 i hi] at p
  contradiction

open Lean in
run_cmd do
  for d in [``all_boundaries_gate,``gate_le_16,``no_literal_at_any_boundary,``no_projected_at_any_boundary] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
