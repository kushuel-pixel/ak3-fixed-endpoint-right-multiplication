import AK3RestartStabilizerChain

namespace AK3.RestartScalar
open MulOpposite AK3.RestartCoset
open AK3.Class31Orbit (fQuot fPi fx fy)
noncomputable section

private theorem scalar_triangular_one {C A : Type} [AddGroup A] :
    Triangular (1 : Equiv.Perm (C × A)) (1 : Equiv.Perm C) :=
  ⟨fun _ => 0,by intro c z; simp⟩

private theorem scalar_triangular_inverse {C A : Type} [AddGroup A]
    {p : Equiv.Perm (C × A)} {q : Equiv.Perm C} (h : Triangular p q) :
    Triangular p.symm q.symm := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun c => -w (q.symm c),?_⟩
  intro c z
  have pre : p (q.symm c,z - w (q.symm c)) = (c,z) := by
    simpa only [Equiv.apply_symm_apply,sub_add_cancel] using hw (q.symm c) (z-w (q.symm c))
  have e := congrArg p.symm pre
  simpa only [Equiv.symm_apply_apply,sub_eq_add_neg] using e.symm

private theorem scalar_triangular_trans {C A : Type} [AddGroup A]
    {p r : Equiv.Perm (C × A)} {q s : Equiv.Perm C}
    (hp : Triangular p q) (hr : Triangular r s) :
    Triangular (p.trans r) (q.trans s) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hr
  refine ⟨fun c => u c + v (q c),?_⟩
  intro c z
  change r (p (c,z)) = (s (q c),z + (u c + v (q c)))
  rw [hu c z,hv (q c) (z+u c),add_assoc]

private theorem scalar_perm_one (J : Subgroup fQuot) :
    rightPerm J 1 = 1 := Equiv.ext (rightMove_one J)

private theorem scalar_perm_inv (J : Subgroup fQuot) (g : fQuot) :
    rightPerm J g⁻¹ = (rightPerm J g).symm := by
  apply Equiv.ext
  intro c
  rfl

variable (J : Subgroup fQuot) (weight : Cos J → ℤ)

def action : Verify.F →* (Equiv.Perm (Cos J × ℤ))ᵐᵒᵖ :=
  FreeGroup.lift fun i : Fin 2 =>
    op (if i=0 then liftX (rightPerm J fx) weight else liftY (rightPerm J fy))

private theorem action_x : action J weight Verify.x = op (liftX (rightPerm J fx) weight) := by
  change FreeGroup.lift _ (FreeGroup.of (0 : Fin 2)) = _
  rw [FreeGroup.lift_apply_of]
  rfl

private theorem action_y : action J weight Verify.y = op (liftY (rightPerm J fy)) := by
  change FreeGroup.lift _ (FreeGroup.of (1 : Fin 2)) = _
  rw [FreeGroup.lift_apply_of]
  rfl

private theorem scalar_triangular (g : Verify.F) :
    Triangular (unop (action J weight g)) (rightPerm J (fPi g)) := by
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · rw [map_one,map_one,scalar_perm_one J]
    exact scalar_triangular_one
  · intro n
    fin_cases n
    · change Triangular (unop (action J weight Verify.x)) (rightPerm J fx)
      rw [action_x]
      exact ⟨weight,fun _ _ => rfl⟩
    · change Triangular (unop (action J weight Verify.y)) (rightPerm J fy)
      rw [action_y]
      exact ⟨fun _ => 0,by intro c z; exact Prod.ext rfl (add_zero z).symm⟩
  · intro n h
    rw [map_inv,map_inv,scalar_perm_inv]
    exact scalar_triangular_inverse h
  · intro a b ha hb
    rw [map_mul,map_mul,rightPerm_mul]
    exact scalar_triangular_trans ha hb

def run (g : Verify.F) (s : Cos J × ℤ) := unop (action J weight g) s
def count (g : Verify.F) (c : Cos J) := (run J weight g (c,0)).2

theorem run_spec (g : Verify.F) (c : Cos J) (v : ℤ) :
    run J weight g (c,v) = (rightMove J (fPi g) c,v + count J weight g c) := by
  obtain ⟨w,hw⟩ := scalar_triangular J weight g
  have h0 : count J weight g c = w c := by
    have e := congrArg Prod.snd (hw c 0)
    change ((unop (action J weight g)) (c,0)).2 = w c
    simpa only [zero_add] using e
  rw [h0]
  exact hw c v

theorem count_one (c : Cos J) : count J weight 1 c = 0 := by
  unfold count run
  rw [map_one]
  rfl

theorem count_mul (g h : Verify.F) (c : Cos J) :
    count J weight (g*h) c = count J weight g c + count J weight h (rightMove J (fPi g) c) := by
  have ch : run J weight (g*h) (c,0) = run J weight h (run J weight g (c,0)) := by
    unfold run
    rw [map_mul]
    rfl
  change (run J weight (g*h) (c,0)).2 = _
  rw [ch,run_spec J weight g c 0,run_spec J weight h]
  simp only [zero_add]

theorem count_x (c : Cos J) : count J weight Verify.x c = weight c := by
  unfold count run
  rw [action_x]
  exact zero_add _

theorem count_X (c : Cos J) :
    count J weight Verify.x⁻¹ c = -weight (rightMove J fx⁻¹ c) := by
  unfold count run
  rw [map_inv,action_x]
  exact zero_sub _

theorem count_y (c : Cos J) : count J weight Verify.y c = 0 := by
  unfold count run
  rw [action_y]
  rfl

theorem count_inv (g : Verify.F) (c : Cos J) :
    count J weight g⁻¹ c = -count J weight g (rightMove J (fPi g)⁻¹ c) := by
  have e := count_mul J weight g⁻¹ g c
  rw [inv_mul_cancel,count_one,map_inv] at e
  omega

theorem count_y_zpow (i : ℤ) (c : Cos J) : count J weight (Verify.y^i) c = 0 := by
  have nat (n : ℕ) (d : Cos J) : count J weight (Verify.y^n) d = 0 := by
    induction n with
    | zero => rw [pow_zero,count_one]
    | succ n ih => rw [pow_succ,count_mul,ih,count_y,add_zero]
  cases i with
  | ofNat n =>
    change count J weight (Verify.y^(n:ℤ)) c = 0
    rw [zpow_natCast,nat]
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,count_inv,nat,neg_zero]

theorem count_closed_conjugate (g z : Verify.F) (c : Cos J)
    (h : rightMove J (fPi z) (rightMove J (fPi g) c) = rightMove J (fPi g) c) :
    count J weight (g*z*g⁻¹) c = count J weight z (rightMove J (fPi g) c) := by
  rw [count_mul,count_mul,map_mul,rightMove_mul,h]
  have e := count_mul J weight g g⁻¹ c
  rw [mul_inv_cancel,count_one] at e
  omega

end
open Lean in
run_cmd do
  for d in [``run_spec,``count_mul,``count_x,``count_X,``count_y_zpow,``count_closed_conjugate] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartScalar
