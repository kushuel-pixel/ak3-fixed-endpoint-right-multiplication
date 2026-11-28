import AK3TerminalPrepShort

namespace AK3.Terminal.Frontier
open AK3.RawCN (NOnly)
open AK3.Terminal.Normalize (terminalB)
open Verify.AtomicSemantics (Move wordRun)

def shortWindow (l n : ℕ) (ps : List (List Move)) : Bool :=
  (List.range' l n).all (fun i => rejectAfter (shortCut i) ps)

theorem short_window_at (l n i : ℕ) (ps : List (List Move))
    (h : shortWindow l n ps=true) (hLo : l ≤ i) (hHi : i < l + n) :
    rejectAfter (shortCut i) ps=true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hLo,hHi⟩)

theorem all_short_one : shortWindow 0 63 onePrep=true := by decide +kernel

theorem two_pilot : shortWindow 0 16 twoPrep=true := by decide +kernel

theorem gate_of_short (i : ℕ) (hi : i≤62) (pre : List Move) (hn : NOnly pre)
    (ps : List (List Move)) (mem : pre∈ps) (h : rejectAfter (shortCut i) ps=true) :
    terminalB (wordRun pre (rawCut i))=false := by
  rw [short_terminal i hi pre hn]
  exact reject_member h mem

open Lean in
run_cmd do
  for d in [``short_window_at,``all_short_one,``two_pilot,``gate_of_short] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
