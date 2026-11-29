import AK3LiftMiddleWord

/-! Tracking the original two-color action, and the obstruction to retaining f = 1. -/
namespace AK3.Lift.MovingColor
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.FirstExcursion AK3.SSeven.Endpoint

/-- An affine coordinate centered at a fixed point can be iterated backwards as well. -/
theorem coordinate_zpow {K P : Type*} [Field K] (coord : P → K) (g : Equiv.Perm P)
    {a : K} (ha : a ≠ 0) (step : ∀ p, coord (g p) = a * coord p) (k : ℤ) (p : P) :
    coord ((g^k) p) = a^k * coord p := by
  have nat (n : ℕ) (q : P) : coord ((g^n) q) = a^n * coord q := by
    induction n generalizing q with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,Equiv.Perm.mul_apply,ih,step,mul_assoc]
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using nat n p
  | negSucc n =>
    simp only [zpow_negSucc]
    have h := nat (n+1) (((g^(n+1))⁻¹) p)
    change coord ((g^(n+1)) ((g^(n+1)).symm p)) = _ at h
    rw [Equiv.apply_symm_apply] at h
    rw [h,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha),one_mul]

theorem original_coordinate (k : ℤ) (p : Point) :
    (action (powerCandidate k) p).1 - 15/4 = (3/4 : ℚ)^k * (p.1 - 15/4) := by
  rw [powerCandidate,map_mul,map_zpow,action_f,one_mul]
  exact coordinate_zpow (fun q : Point => q.1 - 15/4) _ (by norm_num) r_coordinate k p

theorem original_center (k : ℤ) (b : Bool) :
    action (powerCandidate k) (15/4,b) = (15/4,if k%2 = 0 then b else !b) := by
  rw [powerCandidate,map_mul,map_zpow,action_f,one_mul]
  let g := action r
  have two : Function.IsFixedPt (⇑(g^2)) ((15/4,b) : Point) := by
    change (action r ^ 2) _ = _
    rw [pow_two,Equiv.Perm.mul_apply,r_center,r_center,Bool.not_not]
  have fixed := two.perm_zpow (k/2)
  change ((g^(2:ℤ))^(k/2)) (15/4,b) = _ at fixed
  change (g^k) _ = _
  conv_lhs => rw [← Int.emod_add_mul_ediv k 2,zpow_add,zpow_mul,Equiv.Perm.mul_apply,fixed]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h|h
  · simp [h]
  · simpa [h,g] using r_center b

theorem original_fixed_iff (k : ℤ) (p : Point) :
    action (powerCandidate k) p = p ↔ k = 0 ∨ (p.1 = 15/4 ∧ k%2 = 0) := by
  rcases p with ⟨t,b⟩
  by_cases hk : k = 0
  · simp [hk,powerCandidate,action_f]
  have neq : (3/4 : ℚ)^k ≠ 1 := by
    intro h
    rcases lt_or_gt_of_ne hk with hn|hp
    · have := (one_lt_zpow_iff_right_of_lt_one₀ (by norm_num : (0:ℚ)<3/4) (by norm_num : (3:ℚ)/4<1)).mpr hn
      linarith
    · have := (zpow_lt_one_iff_right_of_lt_one₀ (by norm_num : (0:ℚ)<3/4) (by norm_num : (3:ℚ)/4<1)).mpr hp
      linarith
  simp only [hk,false_or]
  constructor
  · intro fix
    have eq := original_coordinate k (t,b)
    rw [fix] at eq
    have prod : ((3/4:ℚ)^k-1)*(t-15/4) = 0 := by dsimp at eq; linarith
    have ht := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr neq))
    subst t
    rw [original_center] at fix
    refine ⟨rfl,?_⟩
    by_contra h
    cases b <;> simp_all
  · rintro ⟨rfl,even⟩
    simp [original_center,even]

/-- In every image killing f, r transports the 12th power of y to its 9th. -/
theorem transports {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1) :
    SemiconjBy (φ r) ((φ Y)^12) ((φ Y)^9) := by
  let x := φ X
  let y := φ Y
  rw [f_form,map_mul,map_inv,mul_inv_eq_one] at hf
  simp only [map_mul,map_pow,map_inv] at hf
  change x⁻¹*y^3*x = y^4 at hf
  have base : x*y^4*x⁻¹ = y^3 := by rw [← hf]; group
  have back : x⁻¹*y^12*x = y^16 := by
    calc _ = (x⁻¹*y^3*x)^4 := by simpa only [inv_inv,← pow_mul] using (conj_pow (a := x⁻¹) (b := y^(3:ℕ)) (i := 4)).symm
         _ = _ := by rw [hf]; group
  have step (j : ℕ) : x*(y^4)^j*x⁻¹ = (y^3)^j := by rw [← conj_pow, base]
  have four : x*y^16*x⁻¹ = y^12 := by simpa only [← pow_mul] using step 4
  have three : x*y^12*x⁻¹ = y^9 := by simpa only [← pow_mul] using step 3
  have form : φ r = x^2*(y^5)⁻¹*x⁻¹*y^5 := by rw [r_form]; simp [x,y]
  have eq : φ r*y^12*(φ r)⁻¹ = y^9 := by
    calc _ = x*x*(y^5)⁻¹*(x⁻¹*y^12*x)*y^5*x⁻¹*x⁻¹ := by rw [form,pow_two]; group
         _ = x*(x*y^16*x⁻¹)*x⁻¹ := by rw [back]; group
         _ = _ := by rw [four,three]
  change φ r * y^12 = y^9 * φ r
  rw [← eq]; group

private theorem iterates {G : Type*} [Group G] {g z : G} (h : SemiconjBy g (z^4) (z^3))
    (n : ℕ) : SemiconjBy (g^n) (z^(4^n)) (z^(3^n)) := by
  induction n with
  | zero => simp [SemiconjBy]
  | succ n ih =>
    have first := ih.pow_right 4
    have last := h.pow_right (3^n)
    simp only [← pow_mul] at first last
    rw [Nat.mul_comm 4] at last
    simpa only [pow_succ' g,pow_succ,Nat.mul_comm 3] using last.mul_left first

/-- Commutation at a nonzero exponent forces an explicit period even in an infinite group. -/
theorem forced_period {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1) {k : ℤ}
    (hk : k ≠ 0) (hc : Commute ((φ r)^k) (φ Y)) :
    (φ Y)^(3*(4^k.natAbs-3^k.natAbs)) = 1 := by
  let n := k.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have comm : Commute ((φ r)^n) (φ Y) := by
    cases k with
    | ofNat j => simpa [n] using hc
    | negSucc j => simpa [n] using hc.inv_left
  let z := (φ Y)^3
  have base : SemiconjBy (φ r) (z^4) (z^3) := by
    simpa only [z,← pow_mul] using transports φ hf
  have transport := iterates base n
  have same := ((comm.pow_right 3).pow_right (4^n)).eq.symm.trans transport.eq
  have powers : z^(4^n) = z^(3^n) := mul_right_cancel same
  have lt : 3^n < 4^n := Nat.pow_lt_pow_left (by decide) hn
  change (φ Y)^(3*(4^n-3^n)) = 1
  rw [pow_mul, pow_sub _ lt.le, powers,mul_inv_cancel]

theorem conjugator_at_nonzero {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1) {k : ℤ}
    (hk : k ≠ 0) (hc : Commute ((φ r)^k) (φ Y)) :
    ((φ Y)^3)⁻¹ * φ r * (φ Y)^3 = φ e := by
  have lt : 3^k.natAbs < 4^k.natAbs :=
    Nat.pow_lt_pow_left (by decide) (Int.natAbs_ne_zero.mpr hk)
  apply conjugator_of_torsion_y φ hf
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by omega,forced_period φ hf hk hc⟩

/-- In any image centralizing the candidate, a nonzero k can distinguish r from e
only if f itself fails to commute with some word of the image. -/
theorem central_barrier {G : Type*} [Group G] (φ : F →* G) {k : ℤ} (hk : k ≠ 0)
    (cf : ∀ w, Commute (φ f) (φ w))
    (cu : ∀ w, Commute (φ (powerCandidate k)) (φ w)) : IsConj (φ r) (φ e) := by
  let ψ := heightCorrection φ f cf
  have value (w : F) : ψ w = φ w * (φ f)^(ey w) := by
    change φ w * (φ f)^(-(ey f)*ey w) = _
    rw [ey_f]; simp
  have hf : ψ f = 1 := by simp [value,ey_f]
  have hr : ψ r = φ r := by simp [value,ey_r]
  have ee : ey e = 0 := by decide +kernel
  have he : ψ e = φ e := by simp [value,ee]
  have comm (w : F) : Commute ((φ r)^k) (φ w) := by
    have h := (cf w).inv_left.mul_left (cu w)
    simpa [powerCandidate] using h
  have hc : Commute ((ψ r)^k) (ψ Y) := by
    rw [hr,value Y]
    exact (comm Y).mul_right ((comm f).zpow_right _)
  have eq := conjugator_at_nonzero ψ hf hk hc
  rw [hr,he] at eq
  exact isConj_iff.mpr ⟨((ψ Y)^3)⁻¹,by simpa only [inv_inv] using eq⟩

open Lean in
run_cmd do
  for name in [``original_coordinate, ``original_center, ``original_fixed_iff, ``transports,
      ``forced_period, ``conjugator_at_nonzero, ``central_barrier] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"

end AK3.Lift.MovingColor
