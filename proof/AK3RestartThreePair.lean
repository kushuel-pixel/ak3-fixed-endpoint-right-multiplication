import AK3RestartThreeSaturation

namespace AK3.RestartThree
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartRefined AK3.RestartHistory AK3.RestartP0
open AK3.RestartBands (baseL)
noncomputable section

variable (J : Subgroup fQuot)

theorem first_pair_score (hL : baseL ≤ J) (hp : J ≠ ⊤) (s : Frame) (hh : History J initial s)
    (g : Verify.F) (k p q : ℤ) (m : ℕ) (hm : 0<m)
    (mem : g*(target k p q)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) (w : Cos J → ℤ) :
    let c := rightMove J (fPi g) (base J)
    w c + w (second J k c) - w (chosenNeg J (k+p+q)) = score J w (target k p q) := by
  let c := rightMove J (fPi g) (base J)
  let N := chosenNeg J (k+p+q)
  obtain ⟨_,h⟩ := uniform_support J hL hp s hh g k p q m hm mem
  have first (i : ℕ) (hi : i < m) : start J k p q c i = c := by
    have e := (h i hi).2.2.2.trans (h 0 hm).2.2.2.symm
    rw [start_zero] at e
    exact e
  let d := w c+w (second J k c)-w N
  have tally (n : ℕ) (hn : n ≤ m) : count J w ((target k p q)^n) c = (n:ℤ)*d := by
    induction n with
    | zero => rw [pow_zero,count_one,Int.natCast_zero,zero_mul]
    | succ i ih =>
      have hi : i < m := by omega
      rw [pow_count_succ,ih (Nat.le_of_lt hi),(h i hi).2.2.1,first i hi,
        Int.natCast_succ,add_mul,one_mul]
  have eq := (tally m (Nat.le_refl _)).symm.trans (history_run J hL s hh w g (target k p q) m mem).2
  exact mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega) eq

theorem both_positive (hL : baseL ≤ J) (hp : J ≠ ⊤) (hne : A5 J ≠ EZero J)
    (s : Frame) (hh : History J initial s) (g : Verify.F) (k p q : ℤ) (m : ℕ) (hm : 0<m)
    (mem : g*(target k p q)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    let c := rightMove J (fPi g) (base J)
    (c = A5 J ∧ second J k c = EZero J) ∨
      (c = EZero J ∧ second J k c = A5 J) := by
  let c := rightMove J (fPi g) (base J)
  let w : Cos J → ℤ := fun c => by
    classical
    exact if c=A5 J then 1 else 0
  have wa : w (A5 J) = 1 := by simp [w]
  have we : w (EZero J) = 0 := by simp [w,hne.symm]
  obtain ⟨_,h5,h56,_,_⟩ := separated J hL hp
  have wb : w (base J) = 0 := by simp [w,h5.symm]
  have wc : w (A6 J) = 0 := by simp [w,h56.symm]
  have wn : w (chosenNeg J (k+p+q)) = 0 := by
    unfold chosenNeg
    split
    · exact wb
    · exact wc
  have eq := first_pair_score J hL hp s hh g k p q m hm mem w
  dsimp only at eq
  rw [wn,sub_zero,score,target_exp,p_weight,q_weight J hL,wb,wc,wa,we] at eq
  have exactOne : w c+w (second J k c)=1 := by
    change w c + w (second J k c) =
      (1-(k+p+q))*(0-0) + 1*(1+0-0) at eq
    simpa only [sub_self,mul_zero,add_zero,sub_zero,one_mul,zero_add] using eq
  have h := (uniform_support J hL hp s hh g k p q m hm mem).2 0 hm
  rw [start_zero] at h
  change w (rightMove J (fPi g) (base J)) + w (second J k (rightMove J (fPi g) (base J))) = 1 at exactOne
  rcases h.1 with a|a <;> rcases h.2.1 with b|b
  · rw [b,a,wa] at exactOne
    omega
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · rw [b,a,we] at exactOne
    omega

end
open Lean in
run_cmd do
  for d in [``first_pair_score,``both_positive] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartThree
