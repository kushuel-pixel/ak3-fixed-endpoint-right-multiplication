import AK3WeightedExitMovingTerminal

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartExit (xY project basisRun lastBlock rowsGroup row1_mem row2_mem
  basis_closure project_basis_run project_block ExcludesEndpoints image_E3 image_D3)
open Verify.AtomicSemantics
noncomputable section

def LiveFix (u : fQuot) : Prop := u ≠ 1 ∧ ∃ q, Fixes u q

theorem lives_conj {u : fQuot} (h : LiveFix u) (a : fQuot) :
    LiveFix (a*u*a⁻¹) := by
  constructor
  · exact fun e => h.1 (by
      calc
        u = a⁻¹*(a*u*a⁻¹)*a := by group
        _ = 1 := by rw [e]; group)
  · obtain ⟨q,hq⟩ := h.2
    refine ⟨run (quotientAction a)⁻¹ q,(fixes_transport _ _ _).mpr ?_⟩
    rwa [← run_mul, inv_mul_cancel, run_one]

theorem lives_inv {u : fQuot} (h : LiveFix u) : LiveFix u⁻¹ := by
  constructor
  · exact fun e => h.1 (inv_eq_one.mp e)
  · obtain ⟨q,hq⟩ := h.2
    refine ⟨q,?_⟩
    unfold Fixes at *
    conv_lhs => rw [←hq]
    rw [map_inv,run_inv_cancel]

/-- After the last block, every row lies in the cyclic subgroup of the
terminal generator if the final Nielsen run reaches it. One nonidentity
preblock row with any lifted fixed point suffices to preclude arrival. -/
theorem one_live_before_last_xy (p : fQuot×fQuot) (hp : LiveFix p.1 ∨ LiveFix p.2)
    (a b : fQuot) (ns : List AK3.RestartHistory.Move) (k : ℤ) :
    basisRun ns (lastBlock p a b) ≠ (1,xY k) := by
  intro hit
  have any (u : fQuot) (hu : LiveFix u) (mem : u∈rowsGroup (lastBlock p a b)) : False := by
    rw [←basis_closure ns (lastBlock p a b),hit] at mem
    have sub : rowsGroup ((1:fQuot),xY k) ≤ Subgroup.closure {xY k} := by
      apply (Subgroup.closure_le _).2
      intro v hv
      rcases (show v=1 ∨ v=xY k by
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hv) with h|h
      · rw [h]; exact (Subgroup.closure ({xY k}:Set fQuot)).one_mem
      · rw [h]; exact Subgroup.mem_closure_singleton_self (xY k)
    obtain ⟨e,he⟩ := Subgroup.mem_closure_singleton.mp (sub mem)
    have nz : e≠0 := by
      intro z
      rw [z,zpow_zero] at he
      exact hu.1 he.symm
    obtain ⟨q,hq⟩ := hu.2
    exact signed_power_no_fixed q k e nz (he.symm ▸ hq)
  rcases hp with h|h
  · exact any _ (lives_conj h a) (row1_mem (lastBlock p a b))
  · exact any _ (lives_conj h b) (row2_mem (lastBlock p a b))

theorem one_live_before_last_E3_D3 (p : GroupState)
    (hp : LiveFix (project p).1 ∨ LiveFix (project p).2)
    (a b : Verify.F) (ns : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock p a b))) := by
  unfold ExcludesEndpoints
  rw [project_basis_run,project_block,image_E3,image_D3]
  exact ⟨one_live_before_last_xy _ hp (fPi a) (fPi b) ns 1,
    one_live_before_last_xy _ hp (fPi a) (fPi b) ns (-3)⟩

end
open Lean in
run_cmd do
  for d in [``lives_conj,``lives_inv,``one_live_before_last_xy,``one_live_before_last_E3_D3] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
