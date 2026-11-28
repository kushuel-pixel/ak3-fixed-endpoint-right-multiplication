import AK3WeightedExitMoving
import AK3WeightedExitTerminal

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartHistory
open AK3.RestartExit (xY project basisRun lastBlock before_last_pullback xy_ne_one
    project_basis_run project_block ExcludesEndpoints image_E3 image_D3 rowsGroup
    row1_mem row2_mem basis_closure)
open Verify.AtomicSemantics
noncomputable section

def RowHasFixes (p : fQuot × fQuot) : Prop :=
    (∃ q, Fixes p.1 q) ∧ (∃ q, Fixes p.2 q)

/-- Separate fixed points suffice at the end of the tracked prefix. The known
target is nonidentity, so at least one of the pulled-back signed powers is nonzero. -/
theorem separate_before_last_xy (p : fQuot × fQuot) (hp : RowHasFixes p)
    (a b : fQuot) (ns : List AK3.RestartHistory.Move) (k : ℤ) :
    basisRun ns (lastBlock p a b) ≠ (1,xY k) := by
  intro hit
  obtain ⟨e,he,h⟩|⟨e,he,h⟩ :=
    before_last_pullback p a b (xY k) (xy_ne_one k) ns hit
  · obtain ⟨q,hq⟩ := hp.1
    rw [h] at hq
    exact signed_power_no_fixed (run (quotientAction a⁻¹) q) k e he
      ((fixes_transport _ _ _).mp (by simpa only [inv_inv] using hq))
  · obtain ⟨q,hq⟩ := hp.2
    rw [h] at hq
    exact signed_power_no_fixed (run (quotientAction b⁻¹) q) k e he
      ((fixes_transport _ _ _).mp (by simpa only [inv_inv] using hq))

theorem separate_before_last_E3_D3 (p : GroupState) (hp : RowHasFixes (project p))
    (a b : Verify.F) (ns : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock p a b))) := by
  unfold ExcludesEndpoints
  rw [project_basis_run,project_block,image_E3,image_D3]
  exact ⟨separate_before_last_xy _ hp (fPi a) (fPi b) ns 1,
    separate_before_last_xy _ hp (fPi a) (fPi b) ns (-3)⟩

theorem actual_common_point (r : Frame) (q : State) (h : CommonFix r q) :
    Fixes (project (actual r)).1 (run (quotientAction (fPi r.t))⁻¹ q) ∧
    Fixes (project (actual r)).2 (run (quotientAction (fPi r.t))⁻¹ q) := by
  have back : run (quotientAction (fPi r.t)) (run (quotientAction (fPi r.t))⁻¹ q)=q := by
    rw [←run_mul,inv_mul_cancel,run_one]
  simp only [project,actual,map_mul,map_inv,fixes_transport,back]
  exact h

theorem moving_before_last_E3_D3 (r : Frame) (hist : MovingHistory startingS r)
    (a b : Verify.F) (ns : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (actual r) a b))) := by
  obtain ⟨q,hq⟩ := moving_keeps hist ⟨base0,startingS_fixed⟩
  have h := actual_common_point r q hq
  exact separate_before_last_E3_D3 _ ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩ a b ns

private def pointGroup (q : State) : Subgroup fQuot where
  carrier := {w | Fixes w q}
  one_mem' := by change Fixes 1 q; unfold Fixes; rw [map_one,run_one]
  mul_mem' := by
    intro a b ha hb
    change Fixes a q at ha
    change Fixes b q at hb
    change Fixes (a*b) q
    unfold Fixes at *
    rw [map_mul,run_mul,ha,hb]
  inv_mem' := by
    intro a ha
    change Fixes a q at ha
    change Fixes a⁻¹ q
    unfold Fixes at *
    conv_lhs => rw [←ha]
    rw [map_inv,run_inv_cancel]

private theorem basis_preserves_common (p : fQuot×fQuot) (q : State)
    (hp : Fixes p.1 q ∧ Fixes p.2 q) (ns : List AK3.RestartHistory.Move) :
    Fixes (basisRun ns p).1 q ∧ Fixes (basisRun ns p).2 q := by
  have h : rowsGroup p ≤ pointGroup q := by
    apply (Subgroup.closure_le _).2
    intro w hw
    rcases (show w=p.1 ∨ w=p.2 by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw) with rfl|rfl
    · exact hp.1
    · exact hp.2
  have h1 := row1_mem (basisRun ns p)
  have h2 := row2_mem (basisRun ns p)
  rw [basis_closure] at h1 h2
  exact ⟨h h1,h h2⟩

/-- A direct specialization on original free-group words, with two independent
conjugation intervals separated/followed by arbitrary Nielsen steps. No
constraint on either interval's relative conjugator. -/
theorem two_arbitrary_blocks_before_E3_D3 (a b c d : Verify.F)
    (middle suffix : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun suffix (lastBlock (basisRun middle
      (lastBlock (evalState AK3.Class31Route.S) a b)) c d))) := by
  let r := reframe startingS a b
  obtain ⟨q,hq⟩ := moving_keeps (arbitrary_initial_jump a b) ⟨base0,startingS_fixed⟩
  have hr : actual r = lastBlock (evalState AK3.Class31Route.S) a b := by
    rw [reframe_actual,startingS_actual]
    rfl
  have h := actual_common_point r q hq
  rw [hr] at h
  apply separate_before_last_E3_D3
  rw [project_basis_run]
  have hh := basis_preserves_common _ _ h middle
  exact ⟨⟨_,hh.1⟩,⟨_,hh.2⟩⟩
end
open Lean in
run_cmd do
  for d in [``separate_before_last_xy,``separate_before_last_E3_D3,``actual_common_point,
    ``moving_before_last_E3_D3,``two_arbitrary_blocks_before_E3_D3] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
