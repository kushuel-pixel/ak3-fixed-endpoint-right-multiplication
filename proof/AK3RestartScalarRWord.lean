import AK3RestartScalarSeeds

namespace AK3.RestartScalar
open AK3.Class31Orbit (fQuot fPi fx)
open AK3.RestartCoset AK3.RestartHistory
open AK3.Class31Height (exponent exponent_mul exponent_inv)
noncomputable section

def rWord (j : ℤ) : Verify.F :=
  Verify.x*Verify.x*Verify.y^(-j)*Verify.x⁻¹*Verify.y^j

theorem rWord_count_lower (J : Subgroup fQuot) (j : ℤ) (c : Cos J) :
    -1 ≤ count J (charge J) (rWord j) c := by
  unfold rWord
  simp only [count_mul,count_x,count_X,count_y_zpow,add_zero]
  have e₀ := (charge_bounds J c).1
  have e₁ := (charge_bounds J (rightMove J (fPi Verify.x) c)).1
  have e₂ := (charge_bounds J
    (rightMove J fx⁻¹ (rightMove J (fPi (Verify.x*Verify.x*Verify.y^(-j))) c))).2
  omega

theorem rWord_power_lower (J : Subgroup fQuot) (j : ℤ) (m : ℕ) (c : Cos J) :
    -(m:ℤ) ≤ count J (charge J) ((rWord j)^m) c := by
  induction m with
  | zero => rw [pow_zero,count_one,Int.natCast_zero,neg_zero]
  | succ m ih =>
    rw [pow_succ,count_mul]
    have hh := rWord_count_lower J j (rightMove J (fPi ((rWord j)^m)) c)
    omega

theorem rWord_exponent (j : ℤ) : expPair (rWord j) = (1,0) := by
  have X₀ : exponent 0 Verify.x = 1 := by unfold exponent Verify.x; rw [FreeGroup.lift_apply_of]; rfl
  have X₁ : exponent 1 Verify.x = 0 := by unfold exponent Verify.x; rw [FreeGroup.lift_apply_of]; rfl
  have Y₀ : exponent 0 Verify.y = 0 := by unfold exponent Verify.y; rw [FreeGroup.lift_apply_of]; rfl
  have Y₁ : exponent 1 Verify.y = 1 := by unfold exponent Verify.y; rw [FreeGroup.lift_apply_of]; rfl
  apply Prod.ext
  · change exponent 0 (rWord j) = 1
    simp only [rWord,exponent_mul,exponent_inv,exponent_zpow,X₀,Y₀,smul_zero]
    decide
  · change exponent 1 (rWord j) = 0
    simp only [rWord,exponent_mul,exponent_inv,exponent_zpow,X₁,Y₁,Int.zsmul_eq_mul,mul_one]
    omega

end
open Lean in
run_cmd do
  for d in [``rWord_count_lower,``rWord_power_lower,``rWord_exponent] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartScalar
