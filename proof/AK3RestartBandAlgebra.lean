import AK3RestartStabilizerChain
import Mathlib.Tactic.Group

namespace AK3.RestartBands
open AK3.Class31Orbit (fQuot fx fy f_relation)
open AK3.RestartCoset
noncomputable section
local notation "x" => fx
local notation "y" => fy

def gA : fQuot := y^(-3 : ℤ)
def gE : fQuot := gA * y^(2 : ℤ) * x * y^(4 : ℤ)
def gB : fQuot := gE * x * y⁻¹
def gF : fQuot := gB * y^(2 : ℤ) * x * y^(-8 : ℤ)
def gC : fQuot := gF * x * y^(7 : ℤ)
def gD : fQuot := gC * x

def connector (s : fQuot) (a : ℤ) (t : fQuot) (b : ℤ) :=
  s * y^a * x * y^(-b) * t⁻¹

def E0 := connector gA 0 gB (-4)
def E1 := connector gB 0 gC 0
def E2 := connector gC 0 gD 0
def E3 := connector gB 1 gD 3
def E4 := connector gA 2 gE (-4)
def E5 := connector gE 0 gB 1
def E6 := connector gB 2 gF 8
def E7 := connector gF 0 gC (-7)

theorem E2_eq : E2 = 1 := by unfold E2 connector gD; group
theorem E4_eq : E4 = 1 := by unfold E4 connector gE; group
theorem E5_eq : E5 = 1 := by unfold E5 connector gB; group
theorem E6_eq : E6 = 1 := by unfold E6 connector gF; group
theorem E7_eq : E7 = 1 := by unfold E7 connector gC; group

def r5 : fQuot := x^(2 : ℤ) * y^(-5 : ℤ) * x⁻¹ * y^(5 : ℤ)
def U : fQuot := x * r5 * x⁻¹
def V0 : fQuot := y^(2 : ℤ) * x^(2 : ℤ) * y^(-5 : ℤ) * x⁻¹ * y^(3 : ℤ)
def W : fQuot := y^(-3 : ℤ) * U * y^(3 : ℤ)

private theorem shift4 : x * y^(4 : ℤ) = y^(3 : ℤ) * x := by
  calc
    _ = x * (x⁻¹ * y^(3 : ℤ) * x) := by rw [f_relation]
    _ = _ := by group

private theorem shiftInv (k : ℤ) : y^(4*k) * x⁻¹ = x⁻¹ * y^(3*k) := by
  have h := map_zpow (MulAut.conj x⁻¹).toMonoidHom (y^(3 : ℤ)) k
  change x⁻¹ * (y^(3 : ℤ))^k * x⁻¹⁻¹ = (x⁻¹ * y^(3 : ℤ) * x⁻¹⁻¹)^k at h
  simp only [inv_inv,f_relation,← zpow_mul] at h
  calc
    _ = (x⁻¹ * y^(3*k) * x) * x⁻¹ := by rw [h]
    _ = _ := by group

private theorem si4 : y^(4 : ℤ) * x⁻¹ = x⁻¹ * y^(3 : ℤ) := by
  simpa only [mul_one] using shiftInv 1
private theorem si8 : y^(8 : ℤ) * x⁻¹ = x⁻¹ * y^(6 : ℤ) := by
  exact shiftInv 2
private theorem si12 : y^(12 : ℤ) * x⁻¹ = x⁻¹ * y^(9 : ℤ) := by
  exact shiftInv 3
private theorem siNeg8 : y^(-8 : ℤ) * x⁻¹ = x⁻¹ * y^(-6 : ℤ) := by
  exact shiftInv (-2)
private theorem x2 : x^(2 : ℤ) = x*x := by simp [zpow_ofNat,pow_two]
private theorem shift6 : y^(6 : ℤ) * x = x * y^(8 : ℤ) := by
  calc
    _ = x * (y^(8 : ℤ) * x⁻¹) * x := by rw [si8]; group
    _ = _ := by group

theorem V0_eq : V0 = E0⁻¹ := by
  simp only [V0,E0,connector,gB,gE,gA,x2]
  calc
    _ = y^(-1 : ℤ) * (y^(3 : ℤ) * x) * x * y^(-5 : ℤ) * x⁻¹ * y^(3 : ℤ) := by group
    _ = _ := by rw [← shift4]; group

theorem U_eq : U = E0 * E1 * E3⁻¹ * E0⁻¹ := by
  simp only [U,r5,E0,E1,E3,connector,gA,gB,gC,gD,gE,gF,x2]
  calc
    _ = (x*x*x) * y^(3 : ℤ) * (x⁻¹ * y^(-6 : ℤ)) * y^(5 : ℤ) * x⁻¹ := by
      rw [← siNeg8]; group
    _ = y^(-3 : ℤ) * (y^(3 : ℤ) * x) * (x*x) * y^(3 : ℤ) *
        x⁻¹ * y^(-5 : ℤ) * (x⁻¹ * y^(3 : ℤ)) := by rw [← si4]; group
    _ = _ := by rw [← shift4]; group

theorem W_eq : W = E0 * E1⁻¹ * E0⁻¹ := by
  simp only [W,U,r5,E0,E1,connector,gA,gB,gC,gE,gF,x2]
  calc
    _ = y^(-3 : ℤ) * (x*x*x) * y^(-5 : ℤ) * (x⁻¹ * y^(9 : ℤ)) *
        y^(-4 : ℤ) * x⁻¹ * y^(3 : ℤ) := by group
    _ = y^(-3 : ℤ) * x * (x * y^(8 : ℤ)) * y^(-8 : ℤ) * x *
        y^(7 : ℤ) * x⁻¹ * y^(-4 : ℤ) * x⁻¹ * y^(3 : ℤ) := by rw [← si12]; group
    _ = _ := by rw [← shift6]; group

end
open Lean in
run_cmd do
  for n in [``E2_eq,``E4_eq,``E5_eq,``E6_eq,``E7_eq,``U_eq,``V0_eq,``W_eq] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartBands
