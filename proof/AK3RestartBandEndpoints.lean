import AK3RestartBandAlgebra

namespace AK3.RestartBands
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset

def baseL : Subgroup fQuot := Subgroup.closure {U,V0,W}

theorem E0_mem (J : Subgroup fQuot) (hL : baseL ≤ J) : E0 ∈ J := by
  have h : V0 ∈ J := hL (Subgroup.subset_closure (by simp))
  rw [V0_eq] at h
  exact J.inv_mem_iff.mp h

theorem E1_mem (J : Subgroup fQuot) (hL : baseL ≤ J) : E1 ∈ J := by
  have h0 := E0_mem J hL
  have h : W ∈ J := hL (Subgroup.subset_closure (by simp))
  have e : E1 = E0⁻¹ * W⁻¹ * E0 := by rw [W_eq]; group
  rw [e]
  exact J.mul_mem (J.mul_mem (J.inv_mem h0) (J.inv_mem h)) h0

theorem E3_mem (J : Subgroup fQuot) (hL : baseL ≤ J) : E3 ∈ J := by
  have h0 := E0_mem J hL
  have h1 := E1_mem J hL
  have h : U ∈ J := hL (Subgroup.subset_closure (by simp))
  have e : E3 = E0⁻¹ * U⁻¹ * E0 * E1 := by rw [U_eq]; group
  rw [e]
  exact J.mul_mem (J.mul_mem (J.mul_mem (J.inv_mem h0) (J.inv_mem h)) h0) h1

theorem endpoint_of_connector (J : Subgroup fQuot) (s t : fQuot) (a b : ℤ)
    (h : connector s a t b ∈ J) :
    rightMove J fx (coset J (s * fy^a)) = coset J (t * fy^b) := by
  have e : connector s a t b * (t * fy^b) = s * fy^a * fx := by unfold connector; group
  have hc : rightMove J (connector s a t b) (coset J 1) = coset J 1 :=
    (rightPerm_base_iff J _).mpr h
  calc
    _ = coset J (s * fy^a * fx) := rfl
    _ = coset J (connector s a t b * (t * fy^b)) := congrArg (coset J) e.symm
    _ = rightMove J (connector s a t b * (t * fy^b)) (coset J 1) := by rw [rightMove_mk,one_mul]
    _ = _ := by rw [rightMove_mul,hc,rightMove_mk,one_mul]

theorem all_endpoints (J : Subgroup fQuot) (hL : baseL ≤ J) :
    rightMove J fx (coset J (gA * fy^(0:ℤ))) = coset J (gB * fy^(-4:ℤ)) ∧
    rightMove J fx (coset J (gB * fy^(0:ℤ))) = coset J (gC * fy^(0:ℤ)) ∧
    rightMove J fx (coset J (gC * fy^(0:ℤ))) = coset J (gD * fy^(0:ℤ)) ∧
    rightMove J fx (coset J (gB * fy^(1:ℤ))) = coset J (gD * fy^(3:ℤ)) ∧
    rightMove J fx (coset J (gA * fy^(2:ℤ))) = coset J (gE * fy^(-4:ℤ)) ∧
    rightMove J fx (coset J (gE * fy^(0:ℤ))) = coset J (gB * fy^(1:ℤ)) ∧
    rightMove J fx (coset J (gB * fy^(2:ℤ))) = coset J (gF * fy^(8:ℤ)) ∧
    rightMove J fx (coset J (gF * fy^(0:ℤ))) = coset J (gC * fy^(-7:ℤ)) :=
  ⟨endpoint_of_connector J gA gB 0 (-4) (E0_mem J hL),
   endpoint_of_connector J gB gC 0 0 (E1_mem J hL),
   endpoint_of_connector J gC gD 0 0 ((show E2 ∈ J by rw [E2_eq]; exact J.one_mem)),
   endpoint_of_connector J gB gD 1 3 (E3_mem J hL),
   endpoint_of_connector J gA gE 2 (-4) ((show E4 ∈ J by rw [E4_eq]; exact J.one_mem)),
   endpoint_of_connector J gE gB 0 1 ((show E5 ∈ J by rw [E5_eq]; exact J.one_mem)),
   endpoint_of_connector J gB gF 2 8 ((show E6 ∈ J by rw [E6_eq]; exact J.one_mem)),
   endpoint_of_connector J gF gC 0 (-7) ((show E7 ∈ J by rw [E7_eq]; exact J.one_mem))⟩

open Lean in
run_cmd do
  for n in [``E0_mem,``E1_mem,``E3_mem,``endpoint_of_connector,``all_endpoints] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartBands
