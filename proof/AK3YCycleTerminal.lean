import AK3YCycleLift

namespace AK3.YCycle
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartExit (xY)
open AK3.WeightedExit (r rShift)
open AK3.YSeam (K)
open MulOpposite
noncomputable section

private theorem y_nat_label (p : State) (m : ℕ) :
    (run ((op Ylift)^m) p).2=p.2 := by
  induction m with
  | zero => rw [pow_zero,run_one]
  | succ m ih =>
    rw [pow_succ,run_mul]
    exact ih

private theorem y_int_label (p : State) (k : ℤ) :
    (run (action (fy^k)) p).2=p.2 := by
  rw [map_zpow,action_y]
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
    p.2 < (run (action (xY k)) p).2 := by
  change p.2 < (run (action (fx*fy^k)) p).2
  rw [map_mul,run_mul,y_int_label,action_x]
  change p.2 < p.2+weight p.1
  have h := weight_pos p.1
  omega

private theorem nat_power_nondecrease (p : State) (k : ℤ) (m : ℕ) :
    p.2≤(run (action ((xY k)^m)) p).2 := by
  induction m with
  | zero => rw [pow_zero,map_one,run_one]
  | succ m ih =>
    rw [pow_succ,map_mul,run_mul]
    exact ih.trans (le_of_lt (strictly _ k))

private theorem nat_power_no_fixed (p : State) (k : ℤ) (m : ℕ) (hm : 0<m) :
    run (action ((xY k)^m)) p≠p := by
  cases m with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hm)
  | succ m =>
    intro h
    rw [pow_succ,map_mul,run_mul] at h
    have u := strictly (run (action ((xY k)^m)) p) k
    rw [h] at u
    exact (not_lt_of_ge (nat_power_nondecrease p k m)) u

theorem signed_power_no_fixed (p : State) (k e : ℤ) (he : e≠0) :
    run (action ((xY k)^e)) p≠p := by
  cases e with
  | ofNat m =>
    have hm : 0<m := by
      cases m with
      | zero => exact False.elim (he rfl)
      | succ n => exact Nat.zero_lt_succ n
    change run (action ((xY k)^(m:ℤ))) p≠p
    rw [zpow_natCast]
    exact nat_power_no_fixed p k m hm
  | negSucc n =>
    rw [show (Int.negSucc n : ℤ)=-((n+1:ℕ):ℤ) by omega,zpow_neg,map_inv,zpow_natCast]
    intro h
    apply nat_power_no_fixed p k (n+1) (by omega)
    calc
      _ = run (action ((xY k)^(n+1:ℕ))) (run (action ((xY k)^(n+1:ℕ)))⁻¹ p) :=
        congrArg (run (action ((xY k)^(n+1:ℕ)))) h.symm
      _ = _ := by rw [←run_mul,inv_mul_cancel,run_one]

def fixesBase : Subgroup fQuot where
  carrier := {g | run (action g) base=base}
  one_mem' := by change run (action 1) base=base; rw [map_one,run_one]
  mul_mem' := by
    intro g h hg hh
    change run (action g) base=base at hg
    change run (action h) base=base at hh
    change run (action (g*h)) base=base
    rw [map_mul,run_mul,hg,hh]
  inv_mem' := by
    intro g h
    change run (action g) base=base at h
    change run (action g⁻¹) base=base
    calc
      _ = run (action g⁻¹) (run (action g) base) := congrArg (run (action g⁻¹)) h.symm
      _ = _ := by rw [map_inv,run_inv_cancel]

theorem y_mem_base (j : ℤ) (hj : j%3=0) : fy^j∈fixesBase := by
  have h : fy^(3:ℕ)∈fixesBase := y3_fixes
  have hb : fy^(3:ℤ)∈fixesBase := by
    rw [show (3:ℤ)=((3:ℕ):ℤ) by decide,zpow_natCast]
    exact h
  have e : j=3*(j/3) := by omega
  have f := fixesBase.zpow_mem hb (j/3)
  rwa [←zpow_mul,←e] at f

theorem K_fixes (j : ℤ) (hj : j%3=0) : K j≤fixesBase := by
  have ru : r∈fixesBase := r_fixes
  have yp := y_mem_base j hj
  apply (Subgroup.closure_le _).mpr
  intro w hw
  rcases (show w=r ∨ w=rShift j by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw) with rfl|rfl
  · exact ru
  · exact fixesBase.mul_mem (fixesBase.mul_mem yp ru) (fixesBase.inv_mem yp)

theorem no_target_in_K_div3 (j k e : ℤ) (hj : j%3=0) (he : e≠0) (w : fQuot) :
    w*(xY k)^e*w⁻¹∉K j := by
  intro hw
  have h := K_fixes j hj hw
  change run (action (w*(xY k)^e*w⁻¹)) base=base at h
  rw [map_mul,map_mul,map_inv,run_mul,run_mul] at h
  apply signed_power_no_fixed (run (action w) base) k e he
  exact (unop (action w)⁻¹).injective (h.trans (run_inv_cancel (action w) base).symm)

theorem no_target_in_K_all (j k e : ℤ) (he : e≠0) (w : fQuot) :
    w*(xY k)^e*w⁻¹∉K j := by
  by_cases h : j%3=0
  · exact no_target_in_K_div3 j k e h he w
  · exact AK3.YSeam.no_target_in_K j k e h he w

end
open Lean in
run_cmd do
  for d in [``signed_power_no_fixed,``y_mem_base,``K_fixes,``no_target_in_K_div3,``no_target_in_K_all] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YCycle
