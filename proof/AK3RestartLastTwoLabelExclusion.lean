import AK3RestartLastTwoSeedKernel

namespace AK3.RestartLastTwo.LabelExclusion
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine AK3.RestartFamily AK3.RestartHistory
open AK3.RestartPointLabels AK3.RestartLastTwo.Weights
open AK3.RestartLastTwo.SeedKernel AK3.RestartLastTwo.AffineLabels
noncomputable section
variable (J : Subgroup fQuot)

def rawTarget (k p q : ℤ) : Verify.F :=
  Verify.x*Verify.y^k*Verify.x*Verify.y^p*Verify.x⁻¹*Verify.y^q

def second (k : ℤ) (c : Cos J) := rightMove J (fy^k) (rightMove J fx c)
def negTarget (k p : ℤ) (c : Cos J) := rightMove J (fy^p) (rightMove J fx (second J k c))
def negSource (k p : ℤ) (c : Cos J) := rightMove J fx⁻¹ (negTarget J k p c)
def next (k p q : ℤ) (c : Cos J) := rightMove J (fy^q) (negSource J k p c)

theorem next_exact (k p q : ℤ) (c : Cos J) :
    rightMove J (fPi (rawTarget k p q)) c = next J k p q c := by
  simp only [rawTarget,map_mul,map_zpow,map_inv,rightMove_mul,next,negSource,negTarget,second]
  rfl


theorem target_label {A : Type} [Group A] (w : Cos J → A) (k p q : ℤ) (c : Cos J) :
    readLabel J w (rawTarget k p q) c = w c * w (second J k c) * (w (negSource J k p c))⁻¹ := by
  simp only [rawTarget,label_mul,label_x,label_y_zpow,label_X,map_mul,map_zpow,rightMove_mul,mul_one,
    second,negSource,negTarget]
  rfl

theorem actual_target_of_order (hL : baseL ≤ J) (hp : J ≠ ⊤) (disj : vertexLine J 0 ≠ vertexLine J 1)
    (plus : Bool) (hd : departure J 5 = departure J (if plus then 1 else 0))
    (k p q : ℤ) (s : Frame) (hh : History J (frame (if plus then 1 else -1)) s)
    (g : Verify.F) (e : ℤ) (he : e ≠ 0) :
    let c := rightMove J (fPi (s.t⁻¹*g)) (coset J 1)
    c=departure J 4 →
    second J k c=departure J (if plus then 0 else 1) →
    negSource J k p c=departure J 6 →
    next J k p q c=c →
    g*(rawTarget k p q)^e*g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  dsimp only
  intro c4 pos neg closed bad
  let K : Subgroup Verify.F := Subgroup.closure {s.u,s.v}
  let cv := (MulAut.conj s.t⁻¹).toMonoidHom
  have back (z : Verify.F) : cv (s.t * z * s.t⁻¹) = z := by
    change s.t⁻¹ * (s.t * z * s.t⁻¹) * (s.t⁻¹)⁻¹ = z
    rw [inv_inv,← mul_assoc s.t⁻¹ (s.t * z) s.t⁻¹,inv_mul_cancel_left,inv_mul_cancel_right]
  have inc : Subgroup.closure {(actual s).1,(actual s).2} ≤ K.comap cv := by
    apply (Subgroup.closure_le _).2
    intro w hw
    rcases (show w=(actual s).1 ∨ w=(actual s).2 by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw) with rfl | rfl
    · change cv (s.t*s.u*s.t⁻¹) ∈ K
      rw [back]
      exact Subgroup.subset_closure (by simp)
    · change cv (s.t*s.v*s.t⁻¹) ∈ K
      rw [back]
      exact Subgroup.subset_closure (by simp)
  have mem := inc bad
  change s.t⁻¹ * (g * (rawTarget k p q)^e * g⁻¹) * (s.t⁻¹)⁻¹ ∈ K at mem
  have eq : s.t⁻¹ * (g * (rawTarget k p q)^e * g⁻¹) * (s.t⁻¹)⁻¹ =
      (s.t⁻¹*g) * (rawTarget k p q)^e * (s.t⁻¹*g)⁻¹ := by
    simp only [mul_inv_rev,inv_inv,mul_assoc]
  rw [eq] at mem
  have quiet : Quiet J (weight J plus) (frame (if plus then 1 else -1)).u ∧
      Quiet J (weight J plus) (frame (if plus then 1 else -1)).v := by
    cases plus
    · exact minus_seed J hL hp disj hd
    · exact plus_seed J hL hp disj hd
  have cl : rightMove J (fPi (rawTarget k p q)) (rightMove J (fPi (s.t⁻¹*g)) (coset J 1)) =
      rightMove J (fPi (s.t⁻¹*g)) (coset J 1) := by rwa [next_exact]
  have v4 : weight J plus (departure J 4) = translate := by
    cases plus <;> exact exact_values J hL hp disj _ hd 4
  have v6 : weight J plus (departure J 6) = reflect*translate := by
    cases plus <;> exact exact_values J hL hp disj _ hd 6
  have vR : weight J plus (departure J (if plus then 0 else 1)) = reflect := by
    cases plus
    · exact exact_values J hL hp disj _ hd 1
    · exact exact_values J hL hp disj _ hd 0
  obtain h := history_blocks_nontrivial J (weight J plus) hh quiet (s.t⁻¹*g) (rawTarget k p q) e cl
  apply h _ mem
  rw [target_label,pos,neg,c4,v4,vR,v6]
  exact ordered_label_nonzero e he

end
open Lean in
run_cmd do
  for d in [``target_label,``actual_target_of_order] do
    let as ← Lean.collectAxioms d
    unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {as}"
end AK3.RestartLastTwo.LabelExclusion
