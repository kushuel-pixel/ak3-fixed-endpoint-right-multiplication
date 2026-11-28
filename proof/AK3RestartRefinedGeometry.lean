import AK3RestartScalarSeeds

namespace AK3.RestartRefined
open AK3.RestartScalar
open AK3.Class31Orbit (fQuot fPi fx fy f_relation)
open AK3.RestartBands AK3.RestartCoset AK3.RestartPorts AK3.RestartP0
noncomputable section

variable (J : Subgroup fQuot)

private theorem base_y_ne (hL : baseL ≤ J) (hp : J ≠ ⊤) (i : ℤ) (hi : i≠0) :
    rightMove J (fy^i) (base J) ≠ base J := by
  intro e
  have h := offset_yPow J hL hp (base J) i
  rw [e] at h
  exact hi (by omega)

private theorem base_band_zero : edgeOf J (base J) = bandEdge J 0 := by
  symm
  apply (edge_iff_source J _ _).2
  refine ⟨1,?_⟩
  change rightMove J (fy^(3*1:ℤ)) (coset J (fy^(-3:ℤ)*fy^(0:ℤ))) = coset J 1
  simp only [rightMove_mk,zpow_zero,mul_one,← zpow_add]; rfl

private theorem second_q_departure :
    rightMove J fx (rightMove J (fy^(2:ℤ)) (base J)) = bandStart J 5 := by
  have shift : fx*fy^(4:ℤ) = fy^(3:ℤ)*fx := by
    rw [← f_relation]
    group
  change rightMove J fx (rightMove J (fy^(2:ℤ)) (base J)) = coset J (gE * fy^(0:ℤ))
  simp only [rightMove_mk,zpow_zero,mul_one,one_mul]
  apply congrArg (coset J)
  unfold gE gA
  rw [mul_assoc (fy^(-3:ℤ)*fy^(2:ℤ)),shift]
  group

private theorem second_q_ne (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    rightMove J fx (rightMove J (fy^(2:ℤ)) (base J)) ≠ base J := by
  intro eq
  rw [second_q_departure] at eq
  have e : bandEdge J 5 = bandEdge J 0 :=
    (congrArg (edgeOf J) eq).trans (base_band_zero J)
  have m := ((band_incoming J hL hp 5 0).1 e).2
  change Int.ModEq 4 (1 + vertexOffset J 1) (-4 + vertexOffset J 1) at m
  exact (by decide : ¬ Int.ModEq 4 1 (-4)) (Int.ModEq.add_right_cancel' _ m)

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

def A6 : Cos J := rightMove J (fy^(3:ℤ)) (base J)
def A5 : Cos J := rightMove J (fy^(2:ℤ)) (base J)
def EZero : Cos J := rightMove J fx (A5 J)

theorem separated (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    A6 J ≠ base J ∧ A5 J ≠ base J ∧ A5 J ≠ A6 J ∧
      EZero J ≠ base J ∧ EZero J ≠ A6 J := by
  refine ⟨base_y_ne J hL hp 3 (by decide),base_y_ne J hL hp 2 (by decide),?_,
    second_q_ne J hL hp,?_⟩
  · intro e
    have h₂ := offset_yPow J hL hp (base J) 2
    have h₃ := offset_yPow J hL hp (base J) 3
    change offset J (A5 J) = _ at h₂
    change offset J (A6 J) = _ at h₃
    rw [e] at h₂
    omega
  · intro e
    have h : edgeOf J (base J) = edgeOf J (A6 J) :=
      (edge_iff_source J _ _).2 ⟨1,rfl⟩
    have t : EZero J = bandStart J 5 := second_q_departure J
    have c : bandEdge J 5 = bandEdge J 0 :=
      ((congrArg (edgeOf J) t.symm).trans (congrArg (edgeOf J) e)).trans
        (h.symm.trans (base_band_zero J))
    have m := ((band_incoming J hL hp 5 0).1 c).2
    change Int.ModEq 4 (1 + vertexOffset J 1) (-4 + vertexOffset J 1) at m
    exact (by decide : ¬ Int.ModEq 4 1 (-4)) (Int.ModEq.add_right_cancel' _ m)

theorem p_weight (w : Cos J → ℤ) :
    count J w P0 (base J) = w (A6 J) - w (base J) := by
  have en : rightMove J (fPi P0) (base J) = base J := by rw [p_image,rightMove_one]
  rw [p_shape] at en ⊢
  rw [count_mul,count_mul,count_mul,count_y_zpow,count_x,count_y_zpow,count_X]
  have t : rightMove J fx⁻¹
      (rightMove J (fPi (Verify.y^(3:ℤ)*Verify.x*Verify.y^(-4:ℤ))) (base J)) = base J := by
    rw [← rightMove_mul]
    exact en
  rw [t,map_zpow]
  change 0+w (A6 J)+0 + -w (base J) = _
  simp only [zero_add,add_zero,sub_eq_add_neg]

theorem q_weight (hL : baseL ≤ J) (w : Cos J → ℤ) :
    count J w Q0 (base J) = w (A5 J) + w (EZero J) - w (base J) := by
  have en : rightMove J (fPi Q0) (base J) = base J :=
    (rightPerm_base_iff J _).2 (by rw [q_image]; exact hL (Subgroup.subset_closure (by simp)))
  rw [q_shape] at en ⊢
  rw [count_mul,count_mul,count_mul,count_mul,count_y_zpow,count_x,count_x,count_y_zpow,count_X]
  have t : rightMove J fx⁻¹
      (rightMove J (fPi (Verify.y^(2:ℤ)*Verify.x*Verify.x*Verify.y^(-1:ℤ))) (base J)) = base J := by
    rw [← rightMove_mul]
    exact en
  rw [t,map_mul fPi (Verify.y^(2:ℤ)) Verify.x,rightMove_mul,map_zpow]
  change 0+w (A5 J)+w (EZero J)+0+ -w (base J) = _
  simp only [zero_add,add_zero,sub_eq_add_neg]

end
open Lean in
run_cmd do
  for d in [``separated,``p_weight,``q_weight] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartRefined
