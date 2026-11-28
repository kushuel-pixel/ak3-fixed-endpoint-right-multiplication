import AK3RestartLastTwoLabelExclusion

namespace AK3.RestartLastTwo.SlimChronology
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartPorts AK3.RestartScalar AK3.RestartHistory AK3.RestartFamily
open AK3.Class31Height (exponent exponent_mul exponent_inv)
open AK3.RestartLastTwo.LabelExclusion
noncomputable section
theorem rawTarget_exp (k p q : ℤ) : expPair (rawTarget k p q) = (1,k+p+q) := by
  have X₀ : exponent 0 Verify.x = 1 := by unfold exponent Verify.x; rw [FreeGroup.lift_apply_of]; rfl
  have X₁ : exponent 1 Verify.x = 0 := by unfold exponent Verify.x; rw [FreeGroup.lift_apply_of]; rfl
  have Y₀ : exponent 0 Verify.y = 0 := by unfold exponent Verify.y; rw [FreeGroup.lift_apply_of]; rfl
  have Y₁ : exponent 1 Verify.y = 1 := by unfold exponent Verify.y; rw [FreeGroup.lift_apply_of]; rfl
  apply Prod.ext
  · change exponent 0 (rawTarget k p q) = 1
    simp only [rawTarget,exponent_mul,exponent_inv,exponent_zpow,X₀,Y₀,smul_zero]
    decide
  · change exponent 1 (rawTarget k p q) = k+p+q
    simp only [rawTarget,exponent_mul,exponent_inv,exponent_zpow,X₁,Y₁,Int.zsmul_eq_mul,mul_one]
    omega

variable (J : Subgroup fQuot)

theorem block_count (w : Cos J → ℤ) (k p q : ℤ) (c : Cos J) :
    count J w (rawTarget k p q) c =
      w c + w (second J k c) - w (negSource J k p c) := by
  simp only [rawTarget,count_mul,count_x,count_y_zpow,count_X,map_mul,map_zpow,rightMove_mul,add_zero,
    second,negSource,negTarget,sub_eq_add_neg]
  rfl

def start (k p q : ℤ) (c : Cos J) (i : ℕ) := rightMove J (fPi ((rawTarget k p q)^i)) c

theorem start_zero (k p q : ℤ) (c : Cos J) : start J k p q c 0 = c := by
  rw [start,pow_zero,map_one,rightMove_one]

theorem start_succ (k p q : ℤ) (c : Cos J) (i : ℕ) :
    start J k p q c (i+1) = next J k p q (start J k p q c i) := by
  simp only [start,pow_succ,map_mul,rightMove_mul,next_exact]

theorem pow_count_succ (w : Cos J → ℤ) (k p q : ℤ) (c : Cos J) (i : ℕ) :
    count J w ((rawTarget k p q)^(i+1)) c =
      count J w ((rawTarget k p q)^i) c +
        (w (start J k p q c i) + w (second J k (start J k p q c i)) -
          w (negSource J k p (start J k p q c i))) := by
  rw [pow_succ,count_mul,block_count]
  rfl

theorem power_upper (w : Cos J → ℤ) (hb : ∀ c, -1 ≤ w c ∧ w c ≤ 1)
    (k p q : ℤ) (c : Cos J) (m : ℕ) :
    count J w ((rawTarget k p q)^m) c ≤ 3*(m:ℤ) := by
  induction m with
  | zero => rw [pow_zero,count_one,Int.natCast_zero,mul_zero]
  | succ i ih =>
    rw [pow_count_succ]
    have a := (hb (start J k p q c i)).2
    have b := (hb (second J k (start J k p q c i))).2
    have d := (hb (negSource J k p (start J k p q c i))).1
    omega


theorem each_saturated (w : Cos J → ℤ) (wb : ∀ q,-1≤w q ∧ w q≤1)
    (k p q : ℤ) (c : Cos J) (m : ℕ)
    (h : count J w ((rawTarget k p q)^m) c = 3*(m:ℤ)) :
    ∀ i < m, w (start J k p q c i)=1 ∧ w (second J k (start J k p q c i))=1 ∧
      w (negSource J k p (start J k p q c i))= -1 := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [pow_count_succ] at h
    have lim := power_upper J w wb k p q c m
    have a := (wb (start J k p q c m)).2
    have b := (wb (second J k (start J k p q c m))).2
    have d := (wb (negSource J k p (start J k p q c m))).1
    intro i hi
    by_cases r : i=m
    · subst i
      omega
    · exact ih (by omega) i (by omega)

theorem pow_count_closed (w : Cos J → ℤ) (k p q : ℤ) (c : Cos J) (m : ℕ)
    (hc : next J k p q c=c) :
    count J w ((rawTarget k p q)^m) c=(m:ℤ)*count J w (rawTarget k p q) c := by
  have hstep : rightMove J (fPi (rawTarget k p q)) c = c :=
    (next_exact J k p q c).trans hc
  have hf (i : ℕ) : rightMove J (fPi ((rawTarget k p q)^i)) c=c := by
    induction i with
    | zero => rw [pow_zero,map_one,rightMove_one]
    | succ i ih => rw [pow_succ,map_mul,rightMove_mul,ih,hstep]
  induction m with
  | zero => rw [pow_zero,count_one,Int.natCast_zero,zero_mul]
  | succ m ih =>
    rw [pow_succ,count_mul,hf,ih,Int.natCast_succ,add_mul,one_mul]


theorem ordered_from_counts (k p q : ℤ) (c a b e : Cos J)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e) (sep : lineOf J a ≠ lineOf J e)
    (m : ℕ) (hm : 0<m)
    (closed : rightMove J (fPi ((rawTarget k p q)^m)) c = c)
    (exact_count : ∀ w : Cos J → ℤ,
      count J w ((rawTarget k p q)^m) c = (m:ℤ)*(w a+w b-w e)) :
    c=b ∧ second J k c=a ∧ negSource J k p c=e ∧ next J k p q c=c := by
  classical
  let w : Cos J → ℤ := fun x => if x=e then -1 else if x=a ∨ x=b then 1 else 0
  have wA : w a=1 := by simp [w,ae]
  have wB : w b=1 := by simp [w,be]
  have wE : w e= -1 := by simp [w]
  have wb (x) : -1≤w x ∧ w x≤1 := by
    dsimp only [w]
    split
    · decide
    · split <;> decide
  have detect_neg {x} (h : w x= -1) : x=e := by
    by_contra ne
    simp only [w,ite_eq_right ne] at h
    split at h <;> omega
  have detect_pos {x} (h : w x=1) : x=a ∨ x=b := by
    by_contra ne
    by_cases ee : x=e
    · simp [w,ee] at h
    · simp [w,ee,ne] at h
  have full := exact_count w
  rw [wA,wB,wE,show (1:ℤ)+1-(-1)=3 by decide,mul_comm (m:ℤ) 3] at full
  have saturated := each_saturated J w wb k p q c m full
  have neg (i : ℕ) (hi : i<m) : negSource J k p (start J k p q c i) = e :=
    detect_neg (saturated i hi).2.2
  have fst : c=a ∨ c=b := by
    have t := (saturated 0 hm).1
    rw [start_zero] at t
    exact detect_pos t
  have neg0 : negSource J k p c=e := by
    have t := neg 0 hm
    rwa [start_zero] at t
  have cyc : c=rightMove J (fy^q) e := by
    have t := neg (m-1) (by omega)
    have e' := start_succ J k p q c (m-1)
    rw [show m-1+1=m by omega] at e'
    change start J k p q c m=c at closed
    rw [closed,next,t] at e'
    exact e'
  have cb : c=b := by
    rcases fst with h | h
    · have eq : lineOf J a = lineOf J e := by
        rw [← h,cyc,lineOf_yPow]
      exact False.elim (sep eq)
    · exact h
  have wrap : next J k p q c=c := by rw [next,neg0,← cyc]
  have secondA : second J k c=a := by
    by_contra hn
    let v : Cos J → ℤ := fun x => if x=a then 1 else 0
    have va : v a=1 := by simp [v]
    have vb : v b=0 := by simp [v,Ne.symm ab]
    have ve : v e=0 := by simp [v,Ne.symm ae]
    have vs : v (second J k c)=0 := by simp [v,hn]
    have vc : v c=0 := by rw [cb,vb]
    have hblock : count J v (rawTarget k p q) c=0 := by
      rw [block_count,vc,vs,neg0,ve]; decide
    have h := exact_count v
    rw [pow_count_closed J v k p q c m wrap,hblock,va,vb,ve,mul_zero] at h
    omega
  exact ⟨cb,secondA,neg0,wrap⟩

end
open Lean in
run_cmd do
  for d in [``rawTarget_exp,``power_upper,``ordered_from_counts] do
    let as ← Lean.collectAxioms d
    unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {as}"
end AK3.RestartLastTwo.SlimChronology
