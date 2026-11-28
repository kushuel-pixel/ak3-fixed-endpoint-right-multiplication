import AK3YSeamRepresent

namespace AK3.YSeam
open AK3.Class31Orbit (fQuot fy fx)
open AK3.RestartExit (xY degree)
open AK3.LeadingN (height height_power height_conj)
open AK3.WeightedExit.BrittonSpelling (Segment eval factor allowed cyclicOK)
noncomputable section

private theorem repeat_zip (p : Segment) (n : ℕ) :
    ((List.replicate n p).zip (List.replicate n p)).all
      (fun x => allowed x.1 x.2)=true := by
  induction n with
  | zero => rfl
  | succ n _ => simp [List.replicate_succ,allowed]

private theorem repeat_cyclic (p : Segment) (n : ℕ) :
    cyclicOK (List.replicate n p)=true := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold cyclicOK
    conv_lhs =>
      arg 1
      arg 2
      simp only [List.replicate_succ,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
        List.take_zero]
      rw [←List.replicate_succ']
    exact repeat_zip p (n+1)

private theorem repeat_eval (p : Segment) (n : ℕ) :
    eval (List.replicate n p)=(factor p)^n := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    change factor p*eval (List.replicate n p)=(factor p)^(n+1)
    rw [ih,pow_succ']

private theorem neg_target (k : ℤ) :
    (xY k)⁻¹=fy^(-k)*factor (false,-k)*(fy^(-k))⁻¹ := by
  simp only [factor,Bool.false_eq_true,ite_false,zpow_neg]
  group

theorem target_power_spelling (k e : ℤ) :
    ∃ (s : List Segment) (c : fQuot),
      cyclicOK s=true ∧ (xY k)^e=c*eval s*c⁻¹ ∧ s.length=e.natAbs := by
  cases e with
  | ofNat n =>
    refine ⟨List.replicate n (true,k),1,repeat_cyclic _ _,?_,by simp⟩
    change (xY k)^(n:ℤ) = _
    rw [zpow_natCast,repeat_eval,inv_one,mul_one,one_mul]
    rfl
  | negSucc n =>
    refine ⟨List.replicate (n+1) (false,-k),fy^(-k),repeat_cyclic _ _,?_,by simp⟩
    rw [show (Int.negSucc n:ℤ)=-((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,
      ←inv_pow,repeat_eval,neg_target]
    exact (map_pow (MulAut.conj (fy^(-k))).toMonoidHom (factor (false,-k)) (n+1)).symm

/-- No conjugate of any nonzero target power lies in the two-label
subgroup when 3 does not divide the displacement. -/
theorem no_target_in_K (j k e : ℤ) (hj : j%3≠0) (he : e≠0) (w : fQuot) :
    w*(xY k)^e*w⁻¹∉K j := by
  intro hw
  let u := w*(xY k)^e*w⁻¹
  have hu : height degree u=e := by
    unfold u
    rw [height_conj,height_power degree _ (AK3.RawCN.xy_height k)]
  have ne : u≠1 := by
    intro h
    rw [h] at hu
    unfold height at hu
    rw [degree.map_one] at hu
    exact he hu.symm
  obtain ⟨s,a,hs,ha,lower,upper⟩ := subgroup_element_long j hj u hw ne
  obtain ⟨t,b,ht,hb,sz⟩ := target_power_spelling k e
  have hc : eval s=(a⁻¹*w*b)*eval t*(a⁻¹*w*b)⁻¹ := by
    calc
      _ = a⁻¹*(a*eval s*a⁻¹)*a := by group
      _ = _ := by rw [←ha]; unfold u; rw [hb]; group
  have lens := AK3.WeightedExit.HNNBinding.cyclic_length_invariant s t hs ht ⟨_,hc⟩
  rw [hu,lens,sz] at lower upper
  omega

end
open Lean in
run_cmd do
  for d in [``target_power_spelling,``no_target_in_K] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.YSeam
