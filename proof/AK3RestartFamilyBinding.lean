import AK3RestartPZeroBinding

namespace AK3.RestartFamily
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartHistory AK3.RestartP0
open AK3.Class31Height (exponent)
open Verify.AtomicSemantics Verify.ReducedWords
noncomputable section

def rawU : Verify.F :=
  Verify.x * (Verify.x^(2:ℤ)*Verify.y^(-5:ℤ)*Verify.x⁻¹*Verify.y^(5:ℤ)) * Verify.x⁻¹
def rawG : Verify.F := Verify.y^(5:ℕ)*Verify.x^(2:ℕ)*(Verify.y⁻¹)^(5:ℕ)*Verify.x⁻¹
def P (n : ℤ) : Verify.F := P0 * rawU^n
def Q (n : ℤ) : Verify.F := (Verify.y⁻¹)^(3:ℕ) * rawG * (P n)⁻¹ * Verify.y^(3:ℕ)

theorem p_zero : P 0 = P0 := by rw [P,zpow_zero,mul_one]
theorem q_zero : Q 0 = Q0 := by rw [Q,p_zero,q_formula,rawG]

theorem rawU_image : fPi rawU = U := by
  unfold rawU
  simp only [map_mul,map_zpow,map_inv]
  rfl

theorem p_image_all (n : ℤ) : fPi (P n) = U^n := by
  rw [P,map_mul,map_zpow,p_image,rawU_image,one_mul]

theorem q_image_all (n : ℤ) : fPi (Q n) = V0 * W^(-n) := by
  unfold Q rawG
  simp only [map_mul,map_inv,map_pow,p_image_all]
  change (fy⁻¹)^(3:ℕ) * (fy^(5:ℕ)*fx^(2:ℕ)*(fy⁻¹)^(5:ℕ)*fx⁻¹) *
    (U^n)⁻¹ * fy^(3:ℕ) = V0*W^(-n)
  have e := map_zpow (MulAut.conj (fy^(-3:ℤ))).toMonoidHom U (-n)
  change fy^(-3:ℤ)*U^(-n)*(fy^(-3:ℤ))⁻¹ =
    (fy^(-3:ℤ)*U*(fy^(-3:ℤ))⁻¹)^(-n) at e
  rw [← zpow_neg,show (-( -3 : ℤ)) = 3 by decide] at e
  unfold V0 W
  rw [← e]
  group

private theorem exp_z (r : Verify.F) (k : ℤ) : expPair (r^k) = k • expPair r :=
  Prod.ext (exponent_zpow 0 r k) (exponent_zpow 1 r k)

private theorem U_exp : expPair rawU = (1,0) := by
  have e : rawU = FreeGroup.mk [xLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,
      XLetter,yLetter,yLetter,yLetter,yLetter,yLetter,XLetter] := rfl
  rw [e]
  apply Prod.ext <;> unfold expPair exponent <;> rw [FreeGroup.lift_mk] <;> rfl

private theorem G_exp : expPair rawG = (1,0) := by
  have e : rawG = FreeGroup.mk [yLetter,yLetter,yLetter,yLetter,yLetter,xLetter,xLetter,
      YLetter,YLetter,YLetter,YLetter,YLetter,XLetter] := rfl
  rw [e]
  apply Prod.ext <;> unfold expPair exponent <;> rw [FreeGroup.lift_mk] <;> rfl

private theorem y_exp : expPair Verify.y = (0,1) := by
  apply Prod.ext <;> unfold expPair exponent Verify.y <;> rw [FreeGroup.lift_apply_of] <;> rfl

theorem p_exp_all (n : ℤ) : expPair (P n) = (n,-1) := by
  rw [P,exp_mul,p_exp,exp_z,U_exp]
  apply Prod.ext
  · change (0:ℤ)+n•(1:ℤ)=n
    simp
  · change (-1:ℤ)+n•(0:ℤ) = -1
    simp

theorem q_exp_all (n : ℤ) : expPair (Q n) = (1-n,1) := by
  simp only [Q,exp_mul,exp_inv,exp_pow,G_exp,p_exp_all,y_exp]
  apply Prod.ext
  · change (3:ℕ) • (-(0:ℤ)) + 1 + -n + (3:ℕ) • (0:ℤ) = 1-n
    simp [sub_eq_add_neg]
  · change (3:ℕ) • (-(1:ℤ)) + 0 + -(-1:ℤ) + (3:ℕ) • (1:ℤ) = 1
    decide

theorem determinant_all (n : ℤ) : determinant (expPair (P n)) (expPair (Q n)) = 1 := by
  rw [p_exp_all,q_exp_all,determinant]
  change n*1-(-1)*(1-n)=1
  ring

def frame (n : ℤ) : Frame := ⟨1,P n,Q n⟩
theorem frame_zero : frame 0 = initial := by simp only [frame,initial,p_zero,q_zero]

theorem seed_images (n : ℤ) : fPi ((frame n).u) ∈ baseL ∧ fPi ((frame n).v) ∈ baseL := by
  have u : U ∈ baseL := Subgroup.subset_closure (by simp)
  have v : V0 ∈ baseL := Subgroup.subset_closure (by simp)
  have w : W ∈ baseL := Subgroup.subset_closure (by simp)
  change fPi (P n) ∈ baseL ∧ fPi (Q n) ∈ baseL
  rw [p_image_all,q_image_all]
  exact ⟨baseL.zpow_mem u n,baseL.mul_mem v (baseL.zpow_mem w (-n))⟩

end
open Lean in
run_cmd do
  for d in [``frame_zero,``p_image_all,``q_image_all,``p_exp_all,``q_exp_all,
      ``determinant_all,``seed_images] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFamily
