import AK3RestartSeedChains
import Mathlib.Tactic.Group

namespace AK3.RestartFreeY
open AK3.Class31Orbit (fQuot fx fy f_relation)
open AK3.RestartBands
noncomputable section
local notation "x" => fx
local notation "y" => fy

def shifted (g : fQuot) : fQuot := x⁻¹ * x⁻¹ * g * x * x
def Up : fQuot := shifted U
def Vp : fQuot := shifted V0
def Wp : fQuot := shifted W
def tStep : fQuot := shifted (y^(3 : ℤ))

private theorem x_two : x^(2:ℤ) = x*x := by simp [zpow_ofNat,pow_two]

theorem pinch (k : ℤ) : x⁻¹ * y^(3*k) * x = y^(4*k) := by
  have h := map_zpow (MulAut.conj x⁻¹).toMonoidHom (y^(3 : ℤ)) k
  change x⁻¹ * (y^(3 : ℤ))^k * x⁻¹⁻¹ = (x⁻¹ * y^(3 : ℤ) * x⁻¹⁻¹)^k at h
  simpa only [inv_inv,f_relation,← zpow_mul] using h

theorem pinchInv (k : ℤ) : x * y^(4*k) * x⁻¹ = y^(3*k) := by
  rw [← pinch k]
  group

theorem up_shift : y^(3:ℤ) * Up = Up * y^(4:ℤ) := by
  have h : (y^(3:ℤ) * Up) * (Up * y^(4:ℤ))⁻¹ = 1 := by
    simp only [Up,shifted,U,r5,x_two]
    calc
      _ = (y^(3 : ℤ) * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ)) * (x * y^(-4 : ℤ) * x⁻¹) * (y^(-5 : ℤ) * x * y^(5 : ℤ) * x⁻¹) := by group
      _ = (y^(3 : ℤ) * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ)) * y^(-3 : ℤ) * (y^(-5 : ℤ) * x * y^(5 : ℤ) * x⁻¹) := by
        rw [show x * y^(-4 : ℤ) * x⁻¹ = y^(-3 : ℤ) from (by simpa only [mul_neg,mul_one] using pinchInv (-1))]
      _ = (y^(3 : ℤ) * x * y^(-5 : ℤ)) * (x⁻¹ * y^(-3 : ℤ) * x) * (y^(5 : ℤ) * x⁻¹) := by group
      _ = (y^(3 : ℤ) * x * y^(-5 : ℤ)) * y^(-4 : ℤ) * (y^(5 : ℤ) * x⁻¹) := by
        rw [show x⁻¹ * y^(-3 : ℤ) * x = y^(-4 : ℤ) from (by simpa only [mul_neg,mul_one] using pinch (-1))]
      _ = (y^(3 : ℤ)) * (x * y^(-4 : ℤ) * x⁻¹) * (1) := by group
      _ = (y^(3 : ℤ)) * y^(-3 : ℤ) * (1) := by
        rw [show x * y^(-4 : ℤ) * x⁻¹ = y^(-3 : ℤ) from (by simpa only [mul_neg,mul_one] using pinchInv (-1))]
      _ = 1 := by group
  calc
    _ = ((y^(3:ℤ) * Up) * (Up * y^(4:ℤ))⁻¹) * (Up * y^(4:ℤ)) := by group
    _ = _ := by rw [h,one_mul]

theorem wp_build_x : Wp * y^(5:ℤ) * Wp * y^(-3:ℤ) * Vp⁻¹ = x := by
  have h : (Wp * y^(5:ℤ) * Wp * y^(-3:ℤ) * Vp⁻¹) * (x)⁻¹ = 1 := by
    simp only [Vp,Wp,shifted,U,V0,W,r5,x_two]
    calc
      _ = (x⁻¹) * (x⁻¹ * y^(-3 : ℤ) * x) * (x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹) * y^(-4 : ℤ) * (x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x⁻¹ * y^(-3 : ℤ) * x = y^(-4 : ℤ) from (by simpa only [mul_neg,mul_one] using pinch (-1))]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ)) * (x⁻¹ * y^(3 : ℤ) * x) * (x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ)) * y^(4 : ℤ) * (x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x⁻¹ * y^(3 : ℤ) * x = y^(4 : ℤ) from pinch (1)]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * x * y^(-5 : ℤ)) * (x⁻¹ * y^(9 : ℤ) * x) * (y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * x * y^(-5 : ℤ)) * y^(12 : ℤ) * (y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x⁻¹ * y^(9 : ℤ) * x = y^(12 : ℤ) from pinch (3)]
      _ = (x⁻¹ * y^(-4 : ℤ) * x) * (x * y^(12 : ℤ) * x⁻¹) * (x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x) * y^(9 : ℤ) * (x⁻¹ * y^(-3 : ℤ) * x * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x * y^(12 : ℤ) * x⁻¹ = y^(9 : ℤ) from pinchInv (3)]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(9 : ℤ)) * (x⁻¹ * y^(-3 : ℤ) * x) * (x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(9 : ℤ)) * y^(-4 : ℤ) * (x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ) * x⁻¹ * y^(3 : ℤ) * x * x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x⁻¹ * y^(-3 : ℤ) * x = y^(-4 : ℤ) from (by simpa only [mul_neg,mul_one] using pinch (-1))]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ)) * (x⁻¹ * y^(3 : ℤ) * x) * (x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x * x * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ)) * y^(4 : ℤ) * (x * y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x⁻¹ * y^(3 : ℤ) * x = y^(4 : ℤ) from pinch (1)]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x * x * y^(-5 : ℤ)) * (x⁻¹ * y^(9 : ℤ) * x) * (y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x * x * y^(-5 : ℤ)) * y^(12 : ℤ) * (y^(-3 : ℤ) * x⁻¹ * x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x⁻¹ * y^(9 : ℤ) * x = y^(12 : ℤ) from pinch (3)]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x) * (x * y^(4 : ℤ) * x⁻¹) * (x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x) * y^(3 : ℤ) * (x⁻¹ * y^(-3 : ℤ) * x * y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x * y^(4 : ℤ) * x⁻¹ = y^(3 : ℤ) from pinchInv (1)]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x * y^(3 : ℤ)) * (x⁻¹ * y^(-3 : ℤ) * x) * (y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ) * x * y^(3 : ℤ)) * y^(-4 : ℤ) * (y^(5 : ℤ) * x⁻¹ * x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x⁻¹ * y^(-3 : ℤ) * x = y^(-4 : ℤ) from (by simpa only [mul_neg,mul_one] using pinch (-1))]
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ)) * (x * y^(4 : ℤ) * x⁻¹) * (x⁻¹ * y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ) * x * y^(5 : ℤ)) * y^(3 : ℤ) * (x⁻¹ * y^(-2 : ℤ) * x) := by
        rw [show x * y^(4 : ℤ) * x⁻¹ = y^(3 : ℤ) from pinchInv (1)]
      _ = (x⁻¹ * y^(-4 : ℤ)) * (x * y^(8 : ℤ) * x⁻¹) * (y^(-2 : ℤ) * x) := by group
      _ = (x⁻¹ * y^(-4 : ℤ)) * y^(6 : ℤ) * (y^(-2 : ℤ) * x) := by
        rw [show x * y^(8 : ℤ) * x⁻¹ = y^(6 : ℤ) from pinchInv (2)]
      _ = 1 := by group
  calc
    _ = ((Wp * y^(5:ℤ) * Wp * y^(-3:ℤ) * Vp⁻¹) * (x)⁻¹) * (x) := by group
    _ = _ := by rw [h,one_mul]

theorem wp_conj : Wp = tStep⁻¹ * Up * tStep := by
  simp only [Wp,tStep,Up,shifted,W]
  group

theorem t_cube : tStep*tStep*tStep = y^(16:ℤ) := by
  unfold tStep shifted
  calc
    _ = x⁻¹ * (x⁻¹ * y^(9:ℤ) * x) * x := by group
    _ = _ := by
      rw [show x⁻¹ * y^(9:ℤ) * x = y^(12:ℤ) from pinch 3]
      exact pinch 4

end
open Lean in
run_cmd do
  for n in [``pinch,``pinchInv,``up_shift,``wp_build_x,``wp_conj,``t_cube] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFreeY
