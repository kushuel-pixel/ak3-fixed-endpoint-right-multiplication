import AK3RestartFamilyBinding
import AK3RestartScalarAction

namespace AK3.RestartFine
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartFamily AK3.RestartBands AK3.RestartP0
noncomputable section

def rawT : Verify.F := Verify.y^(-3:ℤ)
def rawW : Verify.F := rawT*rawU*rawT⁻¹
def rawV : Verify.F := rawT*rawG*rawT⁻¹
def shiftedP0 : Verify.F := rawT*P0*rawT⁻¹

theorem rawT_image : fPi rawT = fy^(-3:ℤ) := map_zpow fPi Verify.y (-3)
theorem rawW_image : fPi rawW = W := by
  rw [rawW,map_mul,map_mul,map_inv,rawT_image,rawU_image,W,← zpow_neg]
  rfl
theorem shifted_image : fPi shiftedP0 = 1 := by
  rw [shiftedP0,map_mul,map_mul,map_inv,p_image,mul_one,mul_inv_cancel]
theorem rawV_image : fPi rawV = V0 := by
  unfold rawV rawG V0
  simp only [map_mul,map_inv,map_pow,rawT_image]
  change fy^(-3:ℤ)*(fy^(5:ℕ)*fx^(2:ℕ)*(fy⁻¹)^(5:ℕ)*fx⁻¹)*(fy^(-3:ℤ))⁻¹ =
    fy^(2:ℤ)*fx^(2:ℤ)*fy^(-5:ℤ)*fx⁻¹*fy^(3:ℤ)
  group

private theorem Tneg : rawT = (Verify.y⁻¹)^(3:ℕ) := by unfold rawT; group
private theorem Tinv : rawT⁻¹ = Verify.y^(3:ℕ) := by unfold rawT; group

theorem q_factor (n : ℤ) : Q n = rawV * rawW^(-n) * shiftedP0⁻¹ := by
  have e := map_zpow (MulAut.conj rawT).toMonoidHom rawU (-n)
  change rawT*rawU^(-n)*rawT⁻¹ = rawW^(-n) at e
  rw [← e,Q,P,← Tneg,← Tinv,zpow_neg]
  unfold rawV shiftedP0
  group

variable (J : Subgroup fQuot) (w : Cos J → ℤ)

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

theorem exact_count_sum (hL : baseL ≤ J) (n : ℤ) :
    count J w (P n) (coset J 1) + count J w (Q n) (coset J 1) =
    count J w P0 (coset J 1) + count J w Q0 (coset J 1) +
      n*(count J w rawU (coset J 1) - count J w rawW (coset J 1)) := by
  have up : fPi rawU ∈ J := by rw [rawU_image]; exact hL (Subgroup.subset_closure (by simp))
  have vp : fPi rawV ∈ J := by rw [rawV_image]; exact hL (Subgroup.subset_closure (by simp))
  have wp : fPi rawW ∈ J := by rw [rawW_image]; exact hL (Subgroup.subset_closure (by simp))
  have pp : fPi P0 ∈ J := by rw [p_image]; exact J.one_mem
  have gp : fPi (rawV*rawW^(-n)) ∈ J := by
    rw [map_mul,map_zpow]; exact J.mul_mem vp (J.zpow_mem wp _)
  have z : Q0 = rawV*shiftedP0⁻¹ := by
    have t := q_factor 0
    rwa [q_zero,neg_zero,zpow_zero,mul_one] at t
  rw [P,count_mul_closed J w pp,count_z_closed J w up,q_factor,
    count_mul_closed J w gp,count_mul_closed J w vp,count_z_closed J w wp,
    z,count_mul_closed J w vp,neg_mul]
  ring

end
open Lean in
run_cmd do
  for d in [``rawW_image,``rawV_image,``shifted_image,``q_factor,``exact_count_sum] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine
