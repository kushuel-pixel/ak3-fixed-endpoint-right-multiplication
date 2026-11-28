import AK3TerminalFrontierFixture

namespace AK3.Terminal.Frontier
open AK3.Terminal.Normalize (terminalB literal_failure terminalB_exact normal_height normalize signSum)
open AK3.Class31Orbit (fPi)
open AK3.Class31Route (E3)
open AK3.RestartExit (D3 degree project xY)
open AK3.RawCN (COnly NOnly)
open AK3.LeadingN (height)
open Verify.AtomicSemantics (Move wordRun evalState)

def Selected (i : ℕ) : Prop := i=3 ∨ i=4 ∨ i=5 ∨ i=11 ∨ i=12

theorem early_gates :
    terminalB (actual 3)=false ∧ terminalB (actual 4)=false ∧ terminalB (actual 5)=false := by
  decide +kernel

theorem later_gates :
    terminalB (actual 11)=false ∧ terminalB (actual 12)=false := by
  decide +kernel

theorem frontier_gate {i : ℕ} (hi : Selected i) : terminalB (actual i)=false := by
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact early_gates.1
  · exact early_gates.2.1
  · exact early_gates.2.2
  · exact later_gates.1
  · exact later_gates.2

private def signature (i : ℕ) : (ℤ×ℤ)×(ℕ×ℕ) :=
  let a := (normalize (actual i).1).2.2
  let b := (normalize (actual i).2).2.2
  ((signSum a,signSum b),(a.length,b.length))

theorem fixed_signatures :
    [3,4,5,11,12].map signature=List.replicate 5 ((1,1),(3,3)) := by decide +kernel

theorem actual_heights {i : ℕ} (hi : Selected i) :
    (height degree (project (evalState (actual i))).1,
      height degree (project (evalState (actual i))).2)=(1,1) := by
  change (height degree (fPi (FreeGroup.mk (actual i).1)),height degree (fPi (FreeGroup.mk (actual i).2)))=(1,1)
  rw [normal_height,normal_height]
  have hr : ∀ j∈([3,4,5,11,12]:List ℕ), signature j=((1,1),(3,3)) := by
    intro j hj
    have hm : signature j ∈ ([3,4,5,11,12]:List ℕ).map signature :=
      List.mem_map.mpr ⟨j,hj,rfl⟩
    rw [fixed_signatures] at hm
    exact (List.mem_replicate.mp hm).2
  exact congrArg Prod.fst (hr i (by simpa [Selected] using hi))

theorem frontier_rejects_projected {i : ℕ} (hi : Selected i) (k : ℤ) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (cs++ns) (actual i)))=(1,xY k) := by
  intro hit
  have h := (terminalB_exact (actual i) k).2 hit
  rw [frontier_gate hi] at h
  contradiction

theorem frontier_rejects_literal {i : ℕ} (hi : Selected i)
    (cs ns : List Move) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (cs++ns) (actual i)≠E3 ∧ wordRun (cs++ns) (actual i)≠D3 :=
  literal_failure _ (frontier_gate hi) cs ns hc hn

theorem actual_E3_control : terminalB E3=true := by decide +kernel

open Lean in
run_cmd do
  for d in [``early_gates,``later_gates,``frontier_gate,``fixed_signatures,``actual_heights,
    ``frontier_rejects_projected,``frontier_rejects_literal,``actual_E3_control] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
