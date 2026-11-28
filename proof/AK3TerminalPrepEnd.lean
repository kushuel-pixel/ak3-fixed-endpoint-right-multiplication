import AK3TerminalPrepWindow16
import AK3TerminalPrepWindow32
import AK3TerminalPrepWindow48

namespace AK3.Terminal.Frontier
open AK3.RawCN (NOnly COnly)
open AK3.Terminal.Normalize (terminalB rowB rowB_spec y_pow_identity)
open AK3.Class31Route (E3)
open AK3.Class31Orbit (fy fPi)
open AK3.RestartExit (D3 project xY)
open Verify.AtomicSemantics (Move wordRun evalState)

theorem all_two_regions (i : ℕ) (h : i≤62) : rejectAfter (shortCut i) twoPrep=true := by
  by_cases a : i<16
  · exact short_window_at 0 16 i twoPrep two_pilot (Nat.zero_le _) (by omega)
  · by_cases b : i<32
    · exact short_window_at 16 16 i twoPrep two_window16 (by omega) (by omega)
    · by_cases c : i<48
      · exact short_window_at 32 16 i twoPrep two_window32 (by omega) (by omega)
      · exact short_window_at 48 15 i twoPrep two_window48 (by omega) (by omega)

theorem physical_prep_gate (i : ℕ) (hi : i≤62) (pre : List Move)
    (hn : NOnly pre) (hl : pre.length≤2) : terminalB (wordRun pre (rawCut i))=false := by
  rcases prep_cover pre hn hl with rfl|one|two
  · exact physical_gate i hi
  · exact gate_of_short i hi pre hn onePrep one
      (short_window_at 0 63 i onePrep all_short_one (Nat.zero_le _) (by omega))
  · exact gate_of_short i hi pre hn twoPrep two (all_two_regions i hi)

theorem no_literal_with_short_prep (i : ℕ) (hi : i≤62) (pre cs ns : List Move)
    (hpre : NOnly pre) (hl : pre.length≤2) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (pre++(cs++ns)) (rawCut i)≠E3 ∧ wordRun (pre++(cs++ns)) (rawCut i)≠D3 :=
  prep_reject_literal _ pre cs ns (physical_prep_gate i hi pre hpre hl) hc hn

theorem no_projected_with_short_prep (i : ℕ) (hi : i≤62) (pre : List Move) (k : ℤ)
    (hpre : NOnly pre) (hl : pre.length≤2) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (pre++(cs++ns)) (rawCut i)))=(1,xY k) :=
  prep_reject_projected _ pre k (physical_prep_gate i hi pre hpre hl)

/-- At raw cut 20, a real additional ID 2 produces a left row that does
pass the row gate; the second row is exactly y in the quotient. A
length-only rejection criterion cannot substitute for the combined gate. -/
theorem zero_height_control :
    rowB (wordRun [.m2] (rawCut 20)).1=true ∧
    (project (evalState (wordRun [.m2] (rawCut 20)))).2=fy ∧ fy≠1 := by
  have hh : NOnly [.m2] := by
    intro m hm
    rw [List.mem_singleton] at hm
    subst m
    decide
  have e : project (evalState (wordRun [.m2] (rawCut 20)))=project (evalState (wordRun [.m2] (shortCut 20))) := by
    rw [nielsen_project _ _ hh,nielsen_project _ _ hh,short_project 20 (by decide)]
  have left : rowB (wordRun [.m2] (shortCut 20)).1=true := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · rw [rowB_spec] at left ⊢
    have eq : fPi (FreeGroup.mk (wordRun [.m2] (rawCut 20)).1) =
        fPi (FreeGroup.mk (wordRun [.m2] (shortCut 20)).1) := congrArg Prod.fst e
    rw [eq]
    exact left
  · rw [e]
    rfl
  · intro h
    have g := (y_pow_identity 1).mp (by rwa [zpow_one] : fy^(1:ℤ)=1)
    omega

open Lean in
run_cmd do
  for d in [``all_two_regions,``physical_prep_gate,``no_literal_with_short_prep,
    ``no_projected_with_short_prep,``zero_height_control] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
