import AK3RestartFineFactor
import AK3RestartFineGeometry
import AK3RestartRefinedGeometry

namespace AK3.RestartFine
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartScalar
open AK3.RestartFamily AK3.RestartRefined AK3.RestartP0 AK3.RestartPorts
noncomputable section
variable (J : Subgroup fQuot) (w : Cos J → ℤ)

private theorem dep_one : coset J 1 = departure J 1 := by
  change coset J 1 = coset J (fy^(-3:ℤ)*fy^(3:ℤ))
  rw [← zpow_add]
  rfl

private theorem shift_dep (k : ℤ) :
    rightMove J (fy^k) (departure J 1) = point J 0 (3+k) :=
  point_shift J 0 3 k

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

private theorem count_W (hL : baseL ≤ J) :
    count J w rawW (coset J 1) =
      w (departure J 7) + w (departure J 8) - w (departure J 9) := by
  have hw : fPi rawW ∈ J := by rw [rawW_image]; exact hL (Subgroup.subset_closure (by simp))
  have close : rightMove J (fPi rawW) (coset J 1) = coset J 1 :=
    (rightPerm_base_iff J _).2 hw
  rw [rawW,map_mul,map_mul,map_inv,rawT_image,rightMove_mul,rightMove_mul] at close
  have cl : rightMove J (fPi rawU) (rightMove J (fy^(-3:ℤ)) (coset J 1)) =
      rightMove J (fy^(-3:ℤ)) (coset J 1) := by
    apply (rightPerm J (fy^(-3:ℤ))⁻¹).injective
    change rightMove J (fy^(-3:ℤ))⁻¹
      (rightMove J (fPi rawU) (rightMove J (fy^(-3:ℤ)) (coset J 1))) =
      rightMove J (fy^(-3:ℤ))⁻¹ (rightMove J (fy^(-3:ℤ)) (coset J 1))
    rw [close,← rightMove_mul,mul_inv_cancel,rightMove_one]
  have h := count_closed_conjugate J w rawT rawU (coset J 1) (by rw [rawT_image]; exact cl)
  change count J w rawW (coset J 1) = _ at h
  rw [h,rawT_image,count_U_from J w _ cl,dep_one J,shift_dep J]
  have x0 : rightMove J fx (point J 0 (3+(-3:ℤ))) = departure J 7 := by
    change rightMove J fx (bandStart J 0) = bandEnd J 0
    exact bands_actual_endpoint J hL 0
  rw [x0,atom_step J hL 7,show arrival J 7 = departure J 8 by rfl]
  change w (departure J 7) + w (departure J 8) -
    w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ)) (rightMove J fx (departure J 8)))) = _
  rw [atom_step J hL 8]
  change w (departure J 7) + w (departure J 8) -
    w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ)) (point J 2 (-7)))) = _
  rw [point_shift]
  change w (departure J 7) + w (departure J 8) - w (rightMove J fx⁻¹ (arrival J 9)) = _
  rw [inverse_x J _ _ (atom_step J hL 9)]

theorem atom_count_sum (hL : baseL ≤ J) (n : ℤ) :
    count J w (P n) (coset J 1) + count J w (Q n) (coset J 1) =
    w (departure J 0)-2*w (departure J 1)+w (departure J 2)+w (departure J 3) +
      n*(w (departure J 4)+w (departure J 5)-w (departure J 6) -
        w (departure J 7)-w (departure J 8)+w (departure J 9)) := by
  have h₀ : A6 J = departure J 0 := by
    change rightMove J (fy^(3:ℤ)) (coset J 1) = _
    rw [dep_one J,shift_dep J]; rfl
  have h₂ : A5 J = departure J 2 := by
    change rightMove J (fy^(2:ℤ)) (coset J 1) = _
    rw [dep_one J,shift_dep J]; rfl
  have h₃ : EZero J = departure J 3 := by
    rw [EZero,h₂,atom_step J hL 2]; rfl
  have p := p_weight J w
  have q := q_weight J hL w
  change count J w P0 (coset J 1) = _ at p
  change count J w Q0 (coset J 1) = _ at q
  rw [exact_count_sum J w hL n,p,q,count_U J w hL,count_W J w hL,h₀,h₂,h₃]
  change _ = _
  rw [show w (AK3.RestartScalar.base J) = w (departure J 1) from congrArg w (dep_one J)]
  ring

end
open Lean in
run_cmd do
  for d in [``atom_count_sum] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine
