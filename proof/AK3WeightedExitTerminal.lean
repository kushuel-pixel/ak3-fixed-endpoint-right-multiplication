import AK3WeightedExitHistory

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartHistory
open AK3.RestartExit (xY project basisRun lastBlock before_last_pullback xy_ne_one
    project_basis_run project_block ExcludesEndpoints image_E3 image_D3)
open Verify.AtomicSemantics MulOpposite
noncomputable section

private theorem y_nat_label (p : State) (m : ℕ) :
    (run ((op Ylift)^m) p).2=p.2 := by
  induction m with
  | zero => rw [pow_zero,run_one]
  | succ m ih =>
    rw [pow_succ,run_mul]
    exact ih

private theorem y_int_label (p : State) (k : ℤ) :
    (run (quotientAction (fy^k)) p).2=p.2 := by
  rw [map_zpow,quotient_y]
  cases k with
  | ofNat m =>
    change (run ((op Ylift)^(m:ℤ)) p).2=p.2
    rw [zpow_natCast]
    exact y_nat_label p m
  | negSucc m =>
    rw [show (Int.negSucc m : ℤ)=-((m+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
    have h := y_nat_label (run ((op Ylift)^(m+1:ℕ))⁻¹ p) (m+1)
    rw [←run_mul,inv_mul_cancel,run_one] at h
    exact h.symm

private theorem strictly (p : State) (k : ℤ) :
    p.2 < (run (quotientAction (xY k)) p).2 := by
  change p.2 < (run (quotientAction (fx*fy^k)) p).2
  rw [map_mul,run_mul,y_int_label,quotient_x]
  change p.2 < p.2+weight p.1
  have h := weight_pos p.1
  omega

private theorem nat_power_nondecrease (p : State) (k : ℤ) (m : ℕ) :
    p.2≤(run (quotientAction ((xY k)^m)) p).2 := by
  induction m with
  | zero => rw [pow_zero,map_one,run_one]
  | succ m ih =>
    rw [pow_succ,map_mul,run_mul]
    exact ih.trans (le_of_lt (strictly _ k))

private theorem nat_power_no_fixed (p : State) (k : ℤ) (m : ℕ) (hm : 0<m) :
    run (quotientAction ((xY k)^m)) p≠p := by
  cases m with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hm)
  | succ m =>
    intro h
    rw [pow_succ,map_mul,run_mul] at h
    have u := strictly (run (quotientAction ((xY k)^m)) p) k
    rw [h] at u
    exact (not_lt_of_ge (nat_power_nondecrease p k m)) u

theorem signed_power_no_fixed (p : State) (k e : ℤ) (he : e≠0) :
    run (quotientAction ((xY k)^e)) p≠p := by
  cases e with
  | ofNat m =>
    have hm : 0<m := by
      cases m with
      | zero => exact False.elim (he rfl)
      | succ n => exact Nat.zero_lt_succ n
    change run (quotientAction ((xY k)^(m:ℤ))) p≠p
    rw [zpow_natCast]
    exact nat_power_no_fixed p k m hm
  | negSucc n =>
    rw [show (Int.negSucc n : ℤ)=-((n+1:ℕ):ℤ) by omega,zpow_neg,map_inv,zpow_natCast]
    intro h
    apply nat_power_no_fixed p k (n+1) (by omega)
    calc
      _ = run (quotientAction ((xY k)^(n+1:ℕ))) (run (quotientAction ((xY k)^(n+1:ℕ)))⁻¹ p) :=
        congrArg (run (quotientAction ((xY k)^(n+1:ℕ)))) h.symm
      _ = _ := by rw [←run_mul,inv_mul_cancel,run_one]

theorem no_conjugate_in_labelKernel (b : fQuot) (k e : ℤ) (he : e≠0) :
    b*(xY k)^e*b⁻¹∉labelKernel := by
  intro h
  change run (quotientAction (b*(xY k)^e*b⁻¹)) base0=base0 at h
  rw [map_mul,map_mul,map_inv,run_mul,run_mul] at h
  apply signed_power_no_fixed (run (quotientAction b) base0) k e he
  have e0 := run_inv_cancel (quotientAction b) base0
  exact (unop (quotientAction b)⁻¹).injective (h.trans e0.symm)

/-- Earlier differences need only preserve the unweighted base point. The two
final conjugators are arbitrary, and there is no restriction on the last Nielsen suffix. -/
theorem before_last_xy (s : Frame) (hist : History baseStabilizer startingS s)
    (a b : fQuot) (ns : List AK3.RestartHistory.Move) (k : ℤ) :
    basisRun ns (lastBlock (project (actual s)) a b)≠(1,xY k) := by
  intro hit
  have status := keeps_invariant hist startingS_fixed
  obtain ⟨e,he,h⟩|⟨e,he,h⟩ :=
    before_last_pullback (project (actual s)) a b (xY k) (xy_ne_one k) ns hit
  · have h₁ : fPi s.u=((fPi s.t)⁻¹*a⁻¹)*(xY k)^e*((fPi s.t)⁻¹*a⁻¹)⁻¹ := by
      change fPi (s.t*s.u*s.t⁻¹)=_ at h
      rw [map_mul,map_mul,map_inv] at h
      calc
        _ = (fPi s.t)⁻¹*(fPi s.t*fPi s.u*(fPi s.t)⁻¹)*fPi s.t := by group
        _ = _ := by rw [h]; group
    exact no_conjugate_in_labelKernel _ k e he (h₁ ▸ status.1)
  · have h₁ : fPi s.v=((fPi s.t)⁻¹*b⁻¹)*(xY k)^e*((fPi s.t)⁻¹*b⁻¹)⁻¹ := by
      change fPi (s.t*s.v*s.t⁻¹)=_ at h
      rw [map_mul,map_mul,map_inv] at h
      calc
        _ = (fPi s.t)⁻¹*(fPi s.t*fPi s.v*(fPi s.t)⁻¹)*fPi s.t := by group
        _ = _ := by rw [h]; group
    exact no_conjugate_in_labelKernel _ k e he (h₁ ▸ status.2)

theorem before_last_E3_D3 (s : Frame) (hist : History baseStabilizer startingS s)
    (a b : Verify.F) (ns : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (actual s) a b))) := by
  unfold ExcludesEndpoints
  rw [project_basis_run,project_block,image_E3,image_D3]
  exact ⟨before_last_xy s hist (fPi a) (fPi b) ns 1,
    before_last_xy s hist (fPi a) (fPi b) ns (-3)⟩

private theorem history_up {J K : Subgroup fQuot} (hJK : J≤K) {s r : Frame}
    (h : History J r s) : History K r s := by
  induction h with
  | nil => exact History.nil
  | snoc h hh ih =>
    cases hh with
    | nl m => exact History.snoc ih (Step.nl _ m)
    | cc a b he => exact History.snoc ih (Step.cc _ a b (hJK he))

/-- In particular, all earlier quotient differences can be arbitrary integer powers of x. -/
theorem x_only_before_last_E3_D3 (s : Frame)
    (hist : History (Subgroup.closure {fx}) startingS s)
    (a b : Verify.F) (ns : List AK3.RestartHistory.Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (actual s) a b))) := by
  have h : Subgroup.closure {fx}≤baseStabilizer :=
    (Subgroup.closure_le _).2 (Set.singleton_subset_iff.mpr x_in_stabilizer)
  exact before_last_E3_D3 s (history_up h hist) a b ns

end
open Lean in
run_cmd do
 for d in [``signed_power_no_fixed,``no_conjugate_in_labelKernel,``before_last_xy,
    ``before_last_E3_D3,``x_only_before_last_E3_D3] do
  let used ← Lean.collectAxioms d
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
