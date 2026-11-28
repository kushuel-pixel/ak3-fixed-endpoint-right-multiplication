import AK3RestartStabilizerChain

namespace AK3.RestartPointLabels
open MulOpposite AK3.RestartCoset
open AK3.Class31Orbit (fQuot fPi fx fy)
noncomputable section

private def liftX {C A : Type} [Group A] (q : Equiv.Perm C) (w : C → A) : Equiv.Perm (C × A) where
  toFun s := (q s.1,s.2*w s.1)
  invFun s := (q.symm s.1,s.2*(w (q.symm s.1))⁻¹)
  left_inv s := by simp [mul_assoc]
  right_inv s := by simp [mul_assoc]

private def liftY {C A : Type} (q : Equiv.Perm C) : Equiv.Perm (C × A) :=
  Equiv.prodCongr q (Equiv.refl A)

private def Triangular {C A : Type} [Group A] (p : Equiv.Perm (C × A)) (q : Equiv.Perm C) : Prop :=
  ∃ w : C → A, ∀ c z, p (c,z) = (q c,z*w c)

private theorem scalar_triangular_one {C A : Type} [Group A] :
    Triangular (1 : Equiv.Perm (C × A)) (1 : Equiv.Perm C) :=
  ⟨fun _ => 1,by intro c z; simp⟩

private theorem scalar_triangular_inverse {C A : Type} [Group A]
    {p : Equiv.Perm (C × A)} {q : Equiv.Perm C} (h : Triangular p q) :
    Triangular p.symm q.symm := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun c => (w (q.symm c))⁻¹,?_⟩
  intro c z
  have pre : p (q.symm c,z * (w (q.symm c))⁻¹) = (c,z) := by
    simpa only [Equiv.apply_symm_apply,inv_mul_cancel_right] using hw (q.symm c) (z * (w (q.symm c))⁻¹)
  have e := congrArg p.symm pre
  simpa only [Equiv.symm_apply_apply] using e.symm

private theorem scalar_triangular_trans {C A : Type} [Group A]
    {p r : Equiv.Perm (C × A)} {q s : Equiv.Perm C}
    (hp : Triangular p q) (hr : Triangular r s) :
    Triangular (p.trans r) (q.trans s) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hr
  refine ⟨fun c => u c * v (q c),?_⟩
  intro c z
  change r (p (c,z)) = (s (q c),z * (u c * v (q c)))
  rw [hu c z,hv (q c) (z*u c),mul_assoc]

private theorem scalar_perm_one (J : Subgroup fQuot) :
    rightPerm J 1 = 1 := Equiv.ext (rightMove_one J)

private theorem scalar_perm_inv (J : Subgroup fQuot) (g : fQuot) :
    rightPerm J g⁻¹ = (rightPerm J g).symm := by
  apply Equiv.ext
  intro c
  rfl

variable {A : Type} [Group A] (J : Subgroup fQuot) (weight : Cos J → A)

def action : Verify.F →* (Equiv.Perm (Cos J × A))ᵐᵒᵖ :=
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
      exact ⟨fun _ => 1,by intro c z; exact Prod.ext rfl (mul_one z).symm⟩
  · intro n h
    rw [map_inv,map_inv,scalar_perm_inv]
    exact scalar_triangular_inverse h
  · intro a b ha hb
    rw [map_mul,map_mul,rightPerm_mul]
    exact scalar_triangular_trans ha hb

def run (g : Verify.F) (s : Cos J × A) := unop (action J weight g) s
def readLabel (g : Verify.F) (c : Cos J) := (run J weight g (c,1)).2

theorem run_spec (g : Verify.F) (c : Cos J) (v : A) :
    run J weight g (c,v) = (rightMove J (fPi g) c,v * readLabel J weight g c) := by
  obtain ⟨w,hw⟩ := scalar_triangular J weight g
  have h0 : readLabel J weight g c = w c := by
    have e := congrArg Prod.snd (hw c 1)
    change ((unop (action J weight g)) (c,1)).2 = w c
    simpa only [one_mul] using e
  rw [h0]
  exact hw c v

theorem label_one (c : Cos J) : readLabel J weight 1 c = 1 := by
  unfold readLabel run
  rw [map_one]
  rfl

theorem label_mul (g h : Verify.F) (c : Cos J) :
    readLabel J weight (g*h) c = readLabel J weight g c * readLabel J weight h (rightMove J (fPi g) c) := by
  have ch : run J weight (g*h) (c,1) = run J weight h (run J weight g (c,1)) := by
    unfold run
    rw [map_mul]
    rfl
  change (run J weight (g*h) (c,1)).2 = _
  rw [ch,run_spec J weight g c 1,run_spec J weight h]
  simp only [one_mul]

theorem label_x (c : Cos J) : readLabel J weight Verify.x c = weight c := by
  unfold readLabel run
  rw [action_x]
  exact one_mul _

theorem label_X (c : Cos J) :
    readLabel J weight Verify.x⁻¹ c = (weight (rightMove J fx⁻¹ c))⁻¹ := by
  unfold readLabel run
  rw [map_inv,action_x]
  exact one_mul _

theorem label_y (c : Cos J) : readLabel J weight Verify.y c = 1 := by
  unfold readLabel run
  rw [action_y]
  rfl

theorem label_inv (g : Verify.F) (c : Cos J) :
    readLabel J weight g⁻¹ c = (readLabel J weight g (rightMove J (fPi g)⁻¹ c))⁻¹ := by
  have e := label_mul J weight g⁻¹ g c
  rw [inv_mul_cancel,label_one,map_inv] at e
  calc
    _ = (readLabel J weight g⁻¹ c * readLabel J weight g (rightMove J (fPi g)⁻¹ c)) *
      (readLabel J weight g (rightMove J (fPi g)⁻¹ c))⁻¹ := by group
    _ = _ := by rw [← e,one_mul]

theorem label_y_zpow (i : ℤ) (c : Cos J) : readLabel J weight (Verify.y^i) c = 1 := by
  have nat (n : ℕ) (d : Cos J) : readLabel J weight (Verify.y^n) d = 1 := by
    induction n with
    | zero => rw [pow_zero,label_one]
    | succ n ih => rw [pow_succ,label_mul,ih,label_y,mul_one]
  cases i with
  | ofNat n =>
    change readLabel J weight (Verify.y^(n:ℤ)) c = 1
    rw [zpow_natCast,nat]
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,label_inv,nat,inv_one]

theorem label_closed_conjugate (g z : Verify.F) (c : Cos J)
    (h : rightMove J (fPi z) (rightMove J (fPi g) c) = rightMove J (fPi g) c) :
    readLabel J weight (g*z*g⁻¹) c =
      readLabel J weight g c * readLabel J weight z (rightMove J (fPi g) c) * (readLabel J weight g c)⁻¹ := by
  rw [label_mul,label_mul,map_mul,rightMove_mul,h,label_inv]
  rw [← rightMove_mul,mul_inv_cancel,rightMove_one]

end
open Lean in
run_cmd do
  for d in [``run_spec,``label_mul,``label_x,``label_X,``label_y_zpow,``label_closed_conjugate] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartPointLabels

