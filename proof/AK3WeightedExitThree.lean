import AK3WeightedExitOneLive

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartHistory (actual reframe)
open AK3.RestartExit (project basisRun basisStep lastBlock rowsGroup row1_mem row2_mem
  basis_closure project_basis_run project_block ExcludesEndpoints)
open Verify.AtomicSemantics
noncomputable section

private theorem fix_one (p : State) : Fixes 1 p := by
  unfold Fixes
  rw [map_one,run_one]

private theorem fix_product {a b : fQuot} {p : State} (ha : Fixes a p) (hb : Fixes b p) :
    Fixes (a*b) p := by
  unfold Fixes at *
  rw [map_mul,run_mul,ha,hb]

private theorem fix_inverse {a : fQuot} {p : State} (ha : Fixes a p) : Fixes a⁻¹ p := by
  unfold Fixes at *
  conv_lhs => rw [←ha]
  rw [map_inv,run_inv_cancel]

private theorem point_basis (p : fQuot×fQuot) (s : State)
    (h : Fixes p.1 s ∧ Fixes p.2 s) (ms : List AK3.RestartHistory.Move) :
    Fixes (basisRun ms p).1 s ∧ Fixes (basisRun ms p).2 s := by
  induction ms generalizing p with
  | nil => exact h
  | cons m ms ih =>
    apply ih (basisStep m p)
    cases m
    · exact ⟨fix_inverse h.1,h.2⟩
    · exact ⟨h.1,fix_inverse h.2⟩
    · exact ⟨fix_product h.1 h.2,h.2⟩
    · exact ⟨h.1,fix_product h.2 h.1⟩
    · exact ⟨fix_product h.1 (fix_inverse h.2),h.2⟩
    · exact ⟨h.1,fix_product h.2 (fix_inverse h.1)⟩
    · exact ⟨h.2,h.1⟩

private theorem carry_fix {u a : fQuot} (h : ∃ q, Fixes u q) :
    ∃ q, Fixes (a*u*a⁻¹) q := by
  obtain ⟨s,hs⟩ := h
  refine ⟨run (quotientAction a)⁻¹ s,(fixes_transport _ _ _).mpr ?_⟩
  rwa [←run_mul,inv_mul_cancel,run_one]

def firstGap (a b : Verify.F) (ms : List AK3.RestartHistory.Move) : GroupState :=
    basisRun ms (lastBlock (evalState AK3.Class31Route.S) a b)

def secondBlock (a b c d : Verify.F) (ms : List AK3.RestartHistory.Move) : GroupState :=
    lastBlock (firstGap a b ms) c d

theorem first_gap_common (a b : Verify.F) (ms : List AK3.RestartHistory.Move) :
    ∃ s, Fixes (project (firstGap a b ms)).1 s ∧ Fixes (project (firstGap a b ms)).2 s := by
  let r := reframe startingS a b
  obtain ⟨q,hq⟩ := moving_keeps (arbitrary_initial_jump a b) ⟨base0,startingS_fixed⟩
  have h := actual_common_point r q hq
  have hr : actual r = lastBlock (evalState AK3.Class31Route.S) a b := by
    rw [AK3.RestartHistory.reframe_actual,startingS_actual]
    rfl
  rw [hr] at h
  unfold firstGap
  rw [project_basis_run]
  exact ⟨_,point_basis _ _ h ms⟩

theorem second_block_both_fix (a b c d : Verify.F) (ms : List AK3.RestartHistory.Move) :
    RowHasFixes (project (secondBlock a b c d ms)) := by
  obtain ⟨s,hs⟩ := first_gap_common a b ms
  unfold secondBlock
  rw [project_block]
  exact ⟨carry_fix ⟨s,hs.1⟩, carry_fix ⟨s,hs.2⟩⟩

theorem second_block_common_if_trivial (a b c d : Verify.F) (ms : List AK3.RestartHistory.Move)
    (h : (project (firstGap a b ms)).1=1 ∨ (project (firstGap a b ms)).2=1) :
    ∃ s, Fixes (project (secondBlock a b c d ms)).1 s ∧
      Fixes (project (secondBlock a b c d ms)).2 s := by
  have hfix := second_block_both_fix a b c d ms
  rcases h with h|h
  · obtain ⟨s,hs⟩ := hfix.2
    refine ⟨s,?_,hs⟩
    unfold secondBlock
    rw [project_block]
    change Fixes (fPi c*(project (firstGap a b ms)).1*(fPi c)⁻¹) s
    rw [h,mul_one,mul_inv_cancel]
    exact fix_one s
  · obtain ⟨s,hs⟩ := hfix.1
    refine ⟨s,hs,?_⟩
    unfold secondBlock
    rw [project_block]
    change Fixes (fPi d*(project (firstGap a b ms)).2*(fPi d)⁻¹) s
    rw [h,mul_one,mul_inv_cancel]
    exact fix_one s

/-- Three arbitrary independent conjugation intervals. The middle two are
separated by an arbitrary Nielsen list in this branch: the sole extra
hypothesis is a trivial quotient row at the end of the first gap. -/
theorem three_blocks_trivial_first_gap (a b c d e f : Verify.F)
    (ms ns last : List AK3.RestartHistory.Move)
    (h : (project (firstGap a b ms)).1=1 ∨ (project (firstGap a b ms)).2=1) :
    ExcludesEndpoints (project (basisRun last
      (lastBlock (basisRun ns (secondBlock a b c d ms)) e f))) := by
  obtain ⟨s,hs⟩ := second_block_common_if_trivial a b c d ms h
  apply separate_before_last_E3_D3
  rw [project_basis_run]
  have k := point_basis _ _ hs ns
  exact ⟨⟨_,k.1⟩,⟨_,k.2⟩⟩

/-- Old-to-new row transport may even be by ambient conjugacy. No letterwise
restriction is imposed on the intervening program if this semantic relation holds. -/
def SameUpTo (u v : fQuot) : Prop :=
    ∃ t : fQuot, v=t*u*t⁻¹ ∨ v=t*u⁻¹*t⁻¹

private theorem transfer_live {u v : fQuot} (h : LiveFix u) (hs : SameUpTo u v) :
    LiveFix v := by
  obtain ⟨t,rfl|rfl⟩ := hs
  · exact lives_conj h t
  · exact lives_conj (lives_inv h) t

def HasSurvivingRow (p q : fQuot×fQuot) : Prop :=
  (p.1≠1 ∧ (SameUpTo p.1 q.1 ∨ SameUpTo p.1 q.2)) ∨
  (p.2≠1 ∧ (SameUpTo p.2 q.1 ∨ SameUpTo p.2 q.2))

/-- When the second gap keeps any nonidentity quotient row up to conjugacy,
inverse, or change of slot, that one row is enough. -/
theorem three_blocks_surviving_row (a b c d e f : Verify.F)
    (ms ns last : List AK3.RestartHistory.Move)
    (h : HasSurvivingRow (project (secondBlock a b c d ms))
      (project (basisRun ns (secondBlock a b c d ms)))) :
    ExcludesEndpoints (project (basisRun last
      (lastBlock (basisRun ns (secondBlock a b c d ms)) e f))) := by
  have fixes := second_block_both_fix a b c d ms
  apply one_live_before_last_E3_D3
  rcases h with ⟨h,hs|hs⟩|⟨h,hs|hs⟩
  · exact Or.inl (transfer_live ⟨h,fixes.1⟩ hs)
  · exact Or.inr (transfer_live ⟨h,fixes.1⟩ hs)
  · exact Or.inl (transfer_live ⟨h,fixes.2⟩ hs)
  · exact Or.inr (transfer_live ⟨h,fixes.2⟩ hs)

end
open Lean in
run_cmd do
  for d in [``first_gap_common,``second_block_both_fix,``second_block_common_if_trivial,
      ``three_blocks_trivial_first_gap,``three_blocks_surviving_row] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
