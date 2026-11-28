import AK3RestartThreeTrace

namespace AK3.RestartThree
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartRefined AK3.RestartHistory AK3.RestartP0
open AK3.RestartBands (baseL)
noncomputable section

variable (J : Subgroup fQuot)

def chosenNeg (s : ℤ) : Cos J := if s=1 then base J else A6 J

def satWeight (s : ℤ) (c : Cos J) : ℤ := by
  classical
  exact if c=chosenNeg J s then -1 else if c=A5 J ∨ c=EZero J then 1 else 0

private theorem satWeight_bounds (s : ℤ) (c : Cos J) :
    -1 ≤ satWeight J s c ∧ satWeight J s c ≤ 1 := by
  unfold satWeight
  split
  · decide
  · split <;> decide

private theorem sat_pos (s : ℤ) (c : Cos J) (e : satWeight J s c = 1) :
    c=A5 J ∨ c=EZero J := by
  unfold satWeight at e
  split at e
  · omega
  · split at e
    · assumption
    · omega

private theorem sat_neg (s : ℤ) (c : Cos J) (e : satWeight J s c = -1) :
    c=chosenNeg J s := by
  unfold satWeight at e
  split at e
  · assumption
  · split at e <;> omega

private theorem sat_score (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (z : Verify.F) (s : ℤ) (h : s=1 ∨ s=2) (e : expPair z=(1,s)) :
    score J (satWeight J s) z = 3 := by
  obtain ⟨h6,h5,h56,hE,hE6⟩ := separated J hL hp
  unfold score
  rw [e,p_weight,q_weight J hL]
  rcases h with rfl|rfl
  · have b : satWeight J 1 (base J) = -1 := by simp [satWeight,chosenNeg]
    have v : satWeight J 1 (A5 J) = 1 := by simp [satWeight,chosenNeg,h5]
    have w : satWeight J 1 (EZero J) = 1 := by simp [satWeight,chosenNeg,hE]
    rw [b,v,w]
    simp
  · have b : satWeight J 2 (base J) = 0 := by
      have h53 : base J ≠ A5 J := h5.symm
      have hE3 : base J ≠ EZero J := hE.symm
      simp [satWeight,chosenNeg,h6.symm,h53,hE3]
    have u : satWeight J 2 (A6 J) = -1 := by simp [satWeight,chosenNeg]
    have v : satWeight J 2 (A5 J) = 1 := by simp [satWeight,chosenNeg,h56]
    have w : satWeight J 2 (EZero J) = 1 := by simp [satWeight,chosenNeg,hE6]
    rw [u,b,v,w]
    decide

private theorem equality_saturates (w : Cos J → ℤ) (hb : ∀ c, -1 ≤ w c ∧ w c ≤ 1)
    (k p q : ℤ) (c : Cos J) (m : ℕ)
    (e : count J w ((target k p q)^m) c = 3*(m:ℤ)) :
    ∀ i<m, w (start J k p q c i)=1 ∧
      w (second J k (start J k p q c i))=1 ∧ w (negSource J k p (start J k p q c i)) = -1 := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [pow_count_succ] at e
    have u := power_upper J w hb k p q c m
    have a := (hb (start J k p q c m)).2
    have b := (hb (second J k (start J k p q c m))).2
    have d := (hb (negSource J k p (start J k p q c m))).1
    have ep : count J w ((target k p q)^m) c = 3*(m:ℤ) := by omega
    intro i hi
    rcases (show i<m ∨ i=m by omega) with hh|rfl
    · exact ih ep i hh
    · exact ⟨by omega,by omega,by omega⟩

theorem uniform_support (hL : baseL ≤ J) (hp : J ≠ ⊤) (s : Frame) (hh : History J initial s)
    (g : Verify.F) (k p q : ℤ) (m : ℕ) (hm : 0<m)
    (mem : g*(target k p q)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    let c := rightMove J (fPi g) (base J)
    let N := chosenNeg J (k+p+q)
    (k+p+q=1 ∨ k+p+q=2) ∧
    ∀ i<m,
      (start J k p q c i = A5 J ∨ start J k p q c i = EZero J) ∧
      (second J k (start J k p q c i) = A5 J ∨ second J k (start J k p q c i) = EZero J) ∧
      negSource J k p (start J k p q c i) = N ∧
      start J k p q c i = rightMove J (fy^q) N := by
  let c := rightMove J (fPi g) (base J)
  let b := k+p+q
  have hs := total_y_height J hL hp s hh g k p q m hm mem
  obtain ⟨cl,h⟩ := history_run J hL s hh (satWeight J b) g (target k p q) m mem
  rw [sat_score J hL hp _ _ hs (target_exp k p q),mul_comm] at h
  have weights := equality_saturates J (satWeight J b) (satWeight_bounds J b) k p q c m h
  have negs (i : ℕ) (hi : i<m) := sat_neg J b _ (weights i hi).2.2
  refine ⟨hs,?_⟩
  intro i hi
  refine ⟨sat_pos J b _ (weights i hi).1,sat_pos J b _ (weights i hi).2.1,negs i hi,?_⟩
  cases i with
  | zero =>
    have e : m-1+1=m := by omega
    have st := start_succ J k p q c (m-1)
    rw [e] at st
    change start J k p q c m = _ at st
    have hc : start J k p q c m = c := cl
    rw [hc,next,negs _ (by omega)] at st
    rw [start_zero]
    exact st
  | succ n =>
    rw [start_succ,next,negs n (by omega)]

end
open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``uniform_support
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartThree
