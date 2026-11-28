import AK3RestartFineAtoms
import AK3RestartPointLabelKernel

namespace AK3.RestartLastTwo.LabelTrace
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine
open AK3.RestartFamily AK3.RestartP0 AK3.RestartPointLabels
noncomputable section
variable {A : Type} [Group A] (J : Subgroup fQuot) (w : Cos J → A)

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

private theorem label_U_from (c : Cos J)
    (close : rightMove J (fPi rawU) c = c) :
    readLabel J w rawU c =
      w c * (w (rightMove J fx c) *
      w (rightMove J fx (rightMove J fx c)) *
      (w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ))
        (rightMove J fx (rightMove J fx (rightMove J fx c))))))⁻¹) * (w c)⁻¹ := by
  rw [repU] at close ⊢
  simp only [label_mul,label_x,label_X,label_y_zpow,map_mul,map_inv,map_zpow,
    rightMove_mul,mul_one] at close ⊢
  simp only [show fPi Verify.x = fx by rfl,show fPi Verify.y = fy by rfl] at close ⊢
  rw [close]

private theorem inverse_x (a b : Cos J) (h : rightMove J fx a = b) :
    rightMove J fx⁻¹ b = a := by
  rw [← h,← rightMove_mul,mul_inv_cancel,rightMove_one]

private theorem label_U (hL : baseL ≤ J) :
    readLabel J w rawU (coset J 1) =
      w (departure J 1) * (w (departure J 4) * w (departure J 5) * (w (departure J 6))⁻¹) * (w (departure J 1))⁻¹ := by
  have u : fPi rawU ∈ J := by rw [rawU_image]; exact hL (Subgroup.subset_closure (by simp))
  have close := (rightPerm_base_iff J _).2 u
  rw [label_U_from J w (coset J 1) close,dep_one J,atom_step J hL 1,
    show arrival J 1 = departure J 4 by rfl]
  change w (departure J 1) * (w (departure J 4) * w (rightMove J fx (departure J 4)) * _) * (w (departure J 1))⁻¹ = _
  rw [atom_step J hL 4,show arrival J 4 = departure J 5 by rfl]
  rw [atom_step J hL 5]
  change w (departure J 1) * (w (departure J 4) * w (departure J 5) *
    (w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ)) (point J 3 0))))⁻¹) * (w (departure J 1))⁻¹ = _
  rw [point_shift]
  change w (departure J 1) * (w (departure J 4) * w (departure J 5) *
    (w (rightMove J fx⁻¹ (arrival J 6)))⁻¹) * (w (departure J 1))⁻¹ = _
  rw [inverse_x J _ _ (atom_step J hL 6)]

private theorem label_W (hL : baseL ≤ J) :
    readLabel J w rawW (coset J 1) =
      w (point J 0 0) * (w (departure J 7) * w (departure J 8) * (w (departure J 9))⁻¹) * (w (point J 0 0))⁻¹ := by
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
  have h := label_closed_conjugate J w rawT rawU (coset J 1) (by rw [rawT_image]; exact cl)
  change readLabel J w rawW (coset J 1) = _ at h
  rw [h,show readLabel J w rawT (coset J 1) = 1 by exact label_y_zpow J w (-3) _,one_mul,inv_one,mul_one,rawT_image,label_U_from J w _ cl,dep_one J,shift_dep J]
  have x0 : rightMove J fx (point J 0 (3+(-3:ℤ))) = departure J 7 := by
    change rightMove J fx (bandStart J 0) = bandEnd J 0
    exact bands_actual_endpoint J hL 0
  rw [x0,atom_step J hL 7,show arrival J 7 = departure J 8 by rfl]
  change w (point J 0 0) * (w (departure J 7) * w (departure J 8) *
    (w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ)) (rightMove J fx (departure J 8)))))⁻¹) * (w (point J 0 0))⁻¹ = _
  rw [atom_step J hL 8]
  change w (point J 0 0) * (w (departure J 7) * w (departure J 8) *
    (w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ)) (point J 2 (-7)))))⁻¹) * (w (point J 0 0))⁻¹ = _
  rw [point_shift]
  change w (point J 0 0) * (w (departure J 7) * w (departure J 8) *
    (w (rightMove J fx⁻¹ (arrival J 9)))⁻¹) * (w (point J 0 0))⁻¹ = _
  rw [inverse_x J _ _ (atom_step J hL 9)]


private theorem p_shape :
    P0 = Verify.y^(3:ℤ)*Verify.x*Verify.y^(-4:ℤ)*Verify.x⁻¹ := by
  have e : FreeGroup.toWord P0 = pReduced := congrArg Prod.fst reduced_pair
  rw [← FreeGroup.mk_toWord (x := P0),e]
  rfl

private theorem q_shape :
    Q0 = Verify.y^(2:ℤ)*Verify.x*Verify.x*Verify.y^(-1:ℤ)*Verify.x⁻¹ := by
  have e : FreeGroup.toWord Q0 = qReduced := congrArg Prod.snd reduced_pair
  rw [← FreeGroup.mk_toWord (x := Q0),e]
  rfl

private theorem p0_path (c : Cos J) :
    readLabel J w P0 c = w (rightMove J (fy^(3:ℤ)) c) * (w c)⁻¹ := by
  have en : rightMove J (fPi P0) c = c := by rw [p_image,rightMove_one]
  rw [p_shape] at en ⊢
  rw [label_mul,label_mul,label_mul,label_y_zpow,label_x,label_y_zpow,label_X]
  have t : rightMove J fx⁻¹
      (rightMove J (fPi (Verify.y^(3:ℤ)*Verify.x*Verify.y^(-4:ℤ))) c) = c := by
    rw [← rightMove_mul]
    exact en
  rw [t,map_zpow,one_mul,mul_one]
  rfl

private theorem q0_path (hL : baseL ≤ J) :
    readLabel J w Q0 (coset J 1) =
      w (departure J 2) * w (departure J 3) * (w (departure J 1))⁻¹ := by
  have en : rightMove J (fPi Q0) (coset J 1) = coset J 1 :=
    (rightPerm_base_iff J _).2 (by rw [q_image]; exact hL (Subgroup.subset_closure (by simp)))
  rw [q_shape] at en ⊢
  rw [label_mul,label_mul,label_mul,label_mul,label_y_zpow,label_x,label_x,label_y_zpow,label_X]
  have t : rightMove J fx⁻¹
      (rightMove J (fPi (Verify.y^(2:ℤ)*Verify.x*Verify.x*Verify.y^(-1:ℤ))) (coset J 1)) = coset J 1 := by
    rw [← rightMove_mul]
    exact en
  rw [t,map_mul fPi (Verify.y^(2:ℤ)) Verify.x,rightMove_mul,map_zpow,
    one_mul,mul_one,dep_one J]
  change w (rightMove J (fy^(2:ℤ)) (departure J 1)) *
    w (rightMove J fx (rightMove J (fy^(2:ℤ)) (departure J 1))) * (w (departure J 1))⁻¹ = _
  rw [shift_dep J]
  change w (departure J 2) * w (rightMove J fx (departure J 2)) * (w (departure J 1))⁻¹ = _
  rw [atom_step J hL 2]
  rfl

private theorem shift_path :
    readLabel J w shiftedP0 (coset J 1) = w (departure J 1) * (w (point J 0 0))⁻¹ := by
  have ex := label_closed_conjugate J w rawT P0 (coset J 1) (by rw [p_image,rightMove_one])
  change readLabel J w shiftedP0 (coset J 1) = _ at ex
  rw [ex,show readLabel J w rawT (coset J 1) = 1 by exact label_y_zpow J w (-3) _,
    one_mul,inv_one,mul_one,rawT_image,p0_path,dep_one J,shift_dep J]
  change w (rightMove J (fy^(3:ℤ)) (point J 0 0)) * (w (point J 0 0))⁻¹ = _
  rw [point_shift]
  rfl

private theorem fix_of_mem {r : Verify.F} (m : fPi r ∈ J) :
    rightMove J (fPi r) (coset J 1) = coset J 1 := (rightPerm_base_iff J _).2 m

theorem p_label (hL : baseL ≤ J) (n : ℤ) :
    readLabel J w (P n) (coset J 1) =
      (w (departure J 0) * (w (departure J 1))⁻¹) *
      (w (departure J 1) * (w (departure J 4) * w (departure J 5) * (w (departure J 6))⁻¹) * (w (departure J 1))⁻¹)^n := by
  have u : fPi rawU ∈ J := by rw [rawU_image]; exact hL (Subgroup.subset_closure (by simp))
  rw [P,label_mul,p_image,rightMove_one,label_zpow_fixed J w rawU _ (fix_of_mem J u),
    label_U J w hL,p0_path,dep_one J,shift_dep J]
  rfl

theorem q_label (hL : baseL ≤ J) (n : ℤ) :
    readLabel J w (Q n) (coset J 1) =
      w (departure J 2) * w (departure J 3) * (w (point J 0 0))⁻¹ *
      (w (point J 0 0) * (w (departure J 7) * w (departure J 8) * (w (departure J 9))⁻¹) * (w (point J 0 0))⁻¹)^(-n) *
      w (point J 0 0) * (w (departure J 1))⁻¹ := by
  have vp : fPi rawV ∈ J := by rw [rawV_image]; exact hL (Subgroup.subset_closure (by simp))
  have wp : fPi rawW ∈ J := by rw [rawW_image]; exact hL (Subgroup.subset_closure (by simp))
  have vw : fPi (rawV*rawW^(-n)) ∈ J := by
    rw [map_mul,map_zpow]; exact J.mul_mem vp (J.zpow_mem wp _)
  have invS (c : Cos J) : rightMove J (fPi shiftedP0)⁻¹ c = c := by
    rw [shifted_image,inv_one,rightMove_one]
  have vl : readLabel J w rawV (coset J 1) =
      w (departure J 2) * w (departure J 3) * (w (point J 0 0))⁻¹ := by
    have z : Q0 = rawV*shiftedP0⁻¹ := by
      have t := q_factor 0
      rwa [q_zero,neg_zero,zpow_zero,mul_one] at t
    have e := q0_path J w hL
    rw [z,label_mul,fix_of_mem J vp,label_inv,invS,shift_path] at e
    rw [← mul_inv_cancel_right (readLabel J w rawV (coset J 1))
      ((w (departure J 1) * (w (point J 0 0))⁻¹)⁻¹),e]
    group
  rw [q_factor,label_mul,fix_of_mem J vw,label_mul,fix_of_mem J vp,
    label_zpow_fixed J w rawW _ (fix_of_mem J wp),label_W J w hL,vl,
    label_inv,invS,shift_path]
  group

end
open Lean in
run_cmd do
  for d in [``p_label,``q_label] do
    let as ← Lean.collectAxioms d
    unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {as}"
end AK3.RestartLastTwo.LabelTrace
