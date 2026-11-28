import AK3RestartRefinedWitness

namespace AK3.RestartThree
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartRefined AK3.RestartHistory AK3.RestartP0
open AK3.RestartBands (baseL)
open AK3.Class31Height (exponent exponent_mul exponent_inv)
noncomputable section

def target (k p q : ℤ) : Verify.F :=
  Verify.x*Verify.y^k*Verify.x*Verify.y^p*Verify.x⁻¹*Verify.y^q

theorem target_exp (k p q : ℤ) : expPair (target k p q) = (1,k+p+q) := by
  have X₀ : exponent 0 Verify.x = 1 := by unfold exponent Verify.x; rw [FreeGroup.lift_apply_of]; rfl
  have X₁ : exponent 1 Verify.x = 0 := by unfold exponent Verify.x; rw [FreeGroup.lift_apply_of]; rfl
  have Y₀ : exponent 0 Verify.y = 0 := by unfold exponent Verify.y; rw [FreeGroup.lift_apply_of]; rfl
  have Y₁ : exponent 1 Verify.y = 1 := by unfold exponent Verify.y; rw [FreeGroup.lift_apply_of]; rfl
  apply Prod.ext
  · change exponent 0 (target k p q) = 1
    simp only [target,exponent_mul,exponent_inv,exponent_zpow,X₀,Y₀,smul_zero]
    decide
  · change exponent 1 (target k p q) = k+p+q
    simp only [target,exponent_mul,exponent_inv,exponent_zpow,X₁,Y₁,Int.zsmul_eq_mul,mul_one]
    omega

variable (J : Subgroup fQuot)

def second (k : ℤ) (c : Cos J) := rightMove J (fy^k) (rightMove J fx c)
def negTarget (k p : ℤ) (c : Cos J) := rightMove J (fy^p) (rightMove J fx (second J k c))
def negSource (k p : ℤ) (c : Cos J) := rightMove J fx⁻¹ (negTarget J k p c)
def next (k p q : ℤ) (c : Cos J) := rightMove J (fy^q) (negSource J k p c)

theorem neg_endpoint (k p : ℤ) (c : Cos J) :
    rightMove J fx (negSource J k p c) = negTarget J k p c := by
  unfold negSource
  rw [← rightMove_mul,inv_mul_cancel,rightMove_one]

theorem next_exact (k p q : ℤ) (c : Cos J) :
    rightMove J (fPi (target k p q)) c = next J k p q c := by
  simp only [target,map_mul,map_zpow,map_inv,rightMove_mul,next,negSource,negTarget,second]
  rfl

theorem block_count (w : Cos J → ℤ) (k p q : ℤ) (c : Cos J) :
    count J w (target k p q) c =
      w c + w (second J k c) - w (negSource J k p c) := by
  simp only [target,count_mul,count_x,count_y_zpow,count_X,map_mul,map_zpow,rightMove_mul,add_zero,
    second,negSource,negTarget,sub_eq_add_neg]
  rfl

def start (k p q : ℤ) (c : Cos J) (i : ℕ) := rightMove J (fPi ((target k p q)^i)) c

theorem start_zero (k p q : ℤ) (c : Cos J) : start J k p q c 0 = c := by
  rw [start,pow_zero,map_one,rightMove_one]

theorem start_succ (k p q : ℤ) (c : Cos J) (i : ℕ) :
    start J k p q c (i+1) = next J k p q (start J k p q c i) := by
  simp only [start,pow_succ,map_mul,rightMove_mul,next_exact]

theorem pow_count_succ (w : Cos J → ℤ) (k p q : ℤ) (c : Cos J) (i : ℕ) :
    count J w ((target k p q)^(i+1)) c =
      count J w ((target k p q)^i) c +
        (w (start J k p q c i) + w (second J k (start J k p q c i)) -
          w (negSource J k p (start J k p q c i))) := by
  rw [pow_succ,count_mul,block_count]
  rfl

theorem power_upper (w : Cos J → ℤ) (hb : ∀ c, -1 ≤ w c ∧ w c ≤ 1)
    (k p q : ℤ) (c : Cos J) (m : ℕ) :
    count J w ((target k p q)^m) c ≤ 3*(m:ℤ) := by
  induction m with
  | zero => rw [pow_zero,count_one,Int.natCast_zero,mul_zero]
  | succ i ih =>
    rw [pow_count_succ]
    have a := (hb (start J k p q c i)).2
    have b := (hb (second J k (start J k p q c i))).2
    have d := (hb (negSource J k p (start J k p q c i))).1
    omega

theorem history_run (hL : baseL ≤ J) (s : Frame) (hh : History J initial s)
    (w : Cos J → ℤ) (g z : Verify.F) (m : ℕ)
    (mem : g*z^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    let c := rightMove J (fPi g) (base J)
    rightMove J (fPi (z^m)) c = c ∧ count J w (z^m) c = (m:ℤ)*score J w z := by
  let c := rightMove J (fPi g) (base J)
  have fit := closure_fits J w s (history_fits J w hh (initial_fits J w hL)) _ mem
  have hfix : rightMove J (fPi (z^m)) c = c := by
    apply (rightPerm J (fPi g)⁻¹).injective
    change rightMove J (fPi g)⁻¹ (rightMove J (fPi (z^m)) c) = rightMove J (fPi g)⁻¹ c
    have en : rightMove J (fPi (g*z^m*g⁻¹)) (base J) = base J :=
      (rightPerm_base_iff J _).2 fit.1
    calc
      _ = rightMove J (fPi (g*z^m*g⁻¹)) (base J) := by simp only [c,map_mul,map_inv,rightMove_mul]
      _ = base J := en
      _ = _ := by
        change base J = rightMove J (fPi g)⁻¹ (rightMove J (fPi g) (base J))
        rw [← rightMove_mul,mul_inv_cancel,rightMove_one]
  have e := fit.2
  change count J w (g*z^m*g⁻¹) (base J) = score J w (g*z^m*g⁻¹) at e
  rw [count_closed_conjugate J w g (z^m) (base J) hfix,score_conj,score_pow] at e
  exact ⟨hfix,e⟩

theorem total_y_height (hL : baseL ≤ J) (hp : J ≠ ⊤) (s : Frame) (hh : History J initial s)
    (g : Verify.F) (k p q : ℤ) (m : ℕ) (hm : 0<m)
    (mem : g*(target k p q)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    k+p+q = 1 ∨ k+p+q = 2 := by
  let a := k+p+q
  have h := (history_run J hL s hh (witness J 1 a) g (target k p q) m mem).2
  rw [witness_score J hL hp _ _ _ (target_exp k p q)] at h
  have u := power_upper J (witness J 1 a) (witness_bounds J 1 a) k p q (rightMove J (fPi g) (base J)) m
  rw [h,mul_comm 3] at u
  have uu := le_of_mul_le_mul_left u (show 0 < (m:ℤ) by omega)
  unfold bound at uu
  change ((2*(1:ℤ).natAbs+(1-a).natAbs+(a-2*1).natAbs:ℕ):ℤ) ≤ 3 at uu
  by_cases h1 : a ≤ 1
  · have ht : (0:ℤ) ≤ 1-a := by omega
    have hz : a-2*1 ≤ 0 := by omega
    simp only [Nat.cast_add, Nat.cast_mul, Int.natAbs_of_nonneg ht,Int.ofNat_natAbs_of_nonpos hz] at uu
    left
    change a=1
    omega
  · by_cases h2 : 2 ≤ a
    · have ht : 1-a ≤ 0 := by omega
      have hz : (0:ℤ) ≤ a-2*1 := by omega
      simp only [Nat.cast_add, Nat.cast_mul, Int.ofNat_natAbs_of_nonpos ht,Int.natAbs_of_nonneg hz] at uu
      right
      change a=2
      omega
    · exfalso
      omega

end
open Lean in
run_cmd do
  for d in [``target_exp,``block_count,``neg_endpoint,``start_succ,``history_run,``total_y_height] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartThree
