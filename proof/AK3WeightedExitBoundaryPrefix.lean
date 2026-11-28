import AK3WeightedExitBoundaryDrift

namespace AK3.WeightedExit
open AK3.Class31Orbit (fPi fy)
open AK3.RestartExit (project basisRun lastBlock ExcludesEndpoints project_basis_run project_block)
open AK3.RestartHistory (Move)
open Verify.AtomicSemantics (GroupState evalState)
noncomputable section

/-- First Nielsen .leftRight on exact S, independently right-conjugate
the second row by y^j, then Nielsen .leftRight followed by .rightLeft.
The optional first conjugation interval is the identity on both rows. -/
def mixedPrefix (j : ℤ) : GroupState :=
  basisRun [.leftRight,.rightLeft] (secondBlock 1 1 1 (Verify.y^j) [.leftRight])

theorem mixed_prefix_project (j : ℤ) :
    project (mixedPrefix j)=(r*rShift j,rShift j*(r*rShift j)) := by
  unfold mixedPrefix secondBlock firstGap
  rw [project_basis_run,project_block,project_basis_run,project_block,map_zpow,map_one]
  have h : (project (evalState AK3.Class31Route.S)).1=1 := start_left_trivial
  have h' : (project (evalState AK3.Class31Route.S)).2=r := rfl
  have hy : fPi Verify.y=fy := rfl
  rw [hy]
  simp only [basisRun,AK3.RestartExit.basisStep,lastBlock,h,h',inv_one,one_mul,mul_one,rShift]

theorem mixed_no_fixed (j : ℤ) (hj : j%3=1) :
    (∀ p, ¬ Fixes (project (mixedPrefix j)).1 p) ∧
    (∀ p, ¬ Fixes (project (mixedPrefix j)).2 p) := by
  rw [mixed_prefix_project]
  constructor
  · intro p h
    have e := congrArg Prod.snd h
    exact (ne_of_gt (r_mul_shift_positive p j hj)) e
  · intro p h
    have e := congrArg Prod.snd h
    have h₁ := shifted_r_nondecreasing p j
    have h₂ := r_mul_shift_positive (runQ (rShift j) p) j hj
    rw [←runQ_mul] at h₂
    exact (ne_of_gt (h₁.trans_lt h₂)) e

/-- A concrete rejection of the previous proof premise, not a positive
path to E3/D3. The free-group words are not replaced by selected quotient lifts. -/
theorem mixed_unit_not_terminal_fix_premise :
    ¬ (LiveFix (project (mixedPrefix 1)).1 ∨ LiveFix (project (mixedPrefix 1)).2) := by
  have e := mixed_no_fixed 1 (by decide +kernel)
  intro h
  rcases h with ⟨_,p,hp⟩|⟨_,p,hp⟩
  · exact e.1 p hp
  · exact e.2 p hp

end
open Lean in
run_cmd do
  for d in [``mixed_prefix_project,``mixed_no_fixed,``mixed_unit_not_terminal_fix_premise] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
