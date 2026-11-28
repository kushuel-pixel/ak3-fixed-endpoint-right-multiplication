import AK3RestartFineAtoms
import AK3RestartNearHeightAffine

namespace AK3.RestartNearHeight
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartScalar
open AK3.RestartFamily AK3.RestartRefined AK3.RestartP0 AK3.RestartFine
open AK3.RestartHeightOne (alpha beta)
noncomputable section
variable (J : Subgroup fQuot) (w : Cos J → ℤ)

private theorem dep_one : coset J 1 = departure J 1 := by
  change coset J 1 = coset J (fy^(-3:ℤ)*fy^(3:ℤ))
  rw [← zpow_add]
  rfl

private theorem repU : rawU =
    Verify.x*(Verify.x*Verify.x*Verify.y^(-5:ℤ)*Verify.x⁻¹*Verify.y^(5:ℤ))*Verify.x⁻¹ := by
  unfold rawU
  rw [show Verify.x^(2:ℤ) = Verify.x*Verify.x by rfl]

private theorem count_U_from (c : Cos J)
    (close : rightMove J (fPi rawU) c = c) :
    count J w rawU c =
      w (rightMove J fx c) +
      w (rightMove J fx (rightMove J fx c)) -
      w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ))
        (rightMove J fx (rightMove J fx (rightMove J fx c))))) := by
  rw [repU] at close ⊢
  simp only [count_mul,count_x,count_X,count_y_zpow,map_mul,map_inv,map_zpow,
    rightMove_mul,add_zero] at close ⊢
  simp only [show fPi Verify.x = fx by rfl,show fPi Verify.y = fy by rfl] at close ⊢
  rw [close]
  ring

private theorem inverse_x (a b : Cos J) (h : rightMove J fx a = b) :
    rightMove J fx⁻¹ b = a := by
  rw [← h,← rightMove_mul,mul_inv_cancel,rightMove_one]

private theorem count_U (hL : baseL ≤ J) :
    count J w rawU (coset J 1) =
      w (departure J 4) + w (departure J 5) - w (departure J 6) := by
  have u : fPi rawU ∈ J := by rw [rawU_image]; exact hL (Subgroup.subset_closure (by simp))
  have close := (rightPerm_base_iff J _).2 u
  rw [count_U_from J w (coset J 1) close,dep_one J,atom_step J hL 1,
    show arrival J 1 = departure J 4 by rfl]
  change w (departure J 4) + w (rightMove J fx (departure J 4)) - _ = _
  rw [atom_step J hL 4,show arrival J 4 = departure J 5 by rfl]
  rw [atom_step J hL 5]
  change w (departure J 4) + w (departure J 5) -
    w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ)) (point J 3 0))) = _
  rw [point_shift]
  change w (departure J 4) + w (departure J 5) - w (rightMove J fx⁻¹ (arrival J 6)) = _
  rw [inverse_x J _ _ (atom_step J hL 6)]



private theorem fixes {g : Verify.F} (h : fPi g ∈ J) :
    rightMove J (fPi g) (coset J 1) = coset J 1 := (rightPerm_base_iff J _).2 h

private theorem count_mul_closed {a : Verify.F} (ha : fPi a ∈ J) (b : Verify.F) :
    count J w (a*b) (coset J 1) = count J w a (coset J 1) + count J w b (coset J 1) := by
  rw [count_mul,fixes J ha]

private theorem count_inv_closed {a : Verify.F} (ha : fPi a ∈ J) :
    count J w a⁻¹ (coset J 1) = -count J w a (coset J 1) := by
  have h := fixes J (show fPi a⁻¹ ∈ J by rw [map_inv]; exact J.inv_mem ha)
  rw [map_inv] at h
  rw [count_inv,h]

private theorem count_nat_closed {a : Verify.F} (ha : fPi a ∈ J) (n : ℕ) :
    count J w (a^n) (coset J 1) = (n:ℤ)*count J w a (coset J 1) := by
  induction n with
  | zero => rw [pow_zero,count_one,Int.natCast_zero,zero_mul]
  | succ k ih =>
    have m : fPi (a^k) ∈ J := by rw [map_pow]; exact J.pow_mem ha k
    rw [pow_succ,count_mul_closed J w m,ih,Int.natCast_succ,add_mul,one_mul]

private theorem count_z_closed {a : Verify.F} (ha : fPi a ∈ J) (n : ℤ) :
    count J w (a^n) (coset J 1) = n*count J w a (coset J 1) := by
  cases n with
  | ofNat k =>
    change count J w (a^(k:ℤ)) (coset J 1) = (k:ℤ)*count J w a (coset J 1)
    rw [zpow_natCast,count_nat_closed J w ha]
  | negSucc k =>
    have m : fPi (a^(k+1:ℕ)) ∈ J := by rw [map_pow]; exact J.pow_mem ha _
    rw [show (Int.negSucc k : ℤ) = -((k+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,
      count_inv_closed J w m,count_nat_closed J w ha,neg_mul]


theorem p_weight_all (hL : baseL ≤ J) (n : ℤ) :
    count J w (P n) (coset J 1) =
      w (departure J 0)-w (departure J 1)+n*(w (departure J 4)+w (departure J 5)-w (departure J 6)) := by
  have p : fPi P0 ∈ J := by rw [p_image]; exact J.one_mem
  have u : fPi rawU ∈ J := by rw [rawU_image]; exact hL (Subgroup.subset_closure (by simp))
  have cc : A6 J = departure J 0 := by
    change rightMove J (fy^(3:ℤ)) (coset J 1) = _
    rw [dep_one J]
    exact point_shift J 0 3 3
  have ea : w (AK3.RestartScalar.base J) = w (departure J 1) := congrArg w (dep_one J)
  have eq : count J w P0 (coset J 1) = w (departure J 0) - w (departure J 1) := by
    have h := p_weight J w
    simpa only [cc,ea] using h
  rw [P,count_mul_closed J w p,count_z_closed J w u n,eq,count_U J w hL]

theorem q_weight_all (hL : baseL ≤ J) (n : ℤ) :
    count J w (Q n) (coset J 1) =
      w (departure J 2)+w (departure J 3)-w (departure J 1)-n*(w (departure J 7)+w (departure J 8)-w (departure J 9)) := by
  have e := atom_count_sum J w hL n
  rw [p_weight_all J w hL n] at e
  calc
    count J w (Q n) (coset J 1) =
      (w (departure J 0)-w (departure J 1)+n*(w (departure J 4)+w (departure J 5)-w (departure J 6))) +
      count J w (Q n) (coset J 1) -
      (w (departure J 0)-w (departure J 1)+n*(w (departure J 4)+w (departure J 5)-w (departure J 6))) := by ring
    _ = _ := by rw [e]; ring

theorem full_count (hL : baseL ≤ J) (n s : ℤ) :
    alpha n s*count J w (P n) (coset J 1)+beta n s*count J w (Q n) (coset J 1) =
      form n s (fun i => w (departure J i)) := by
  rw [p_weight_all J w hL n,q_weight_all J w hL n,form]

end
open Lean in
run_cmd do
  for d in [``p_weight_all,``q_weight_all,``full_count] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
