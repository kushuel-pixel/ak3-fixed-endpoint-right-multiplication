import AK3LiftMovingColor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero

/-! Real affine actions of the quotient by f r^k, anchored at the original rational action. -/
namespace AK3.Lift.MovingAffine
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord AK3.SSeven.Endpoint

private def S3 (b : ℝ) := 1+b+b^2
private def S4 (b : ℝ) := S3 b+b^3
private def S5 (b : ℝ) := S4 b+b^4
noncomputable def centerR (a b : ℝ) := a*S5 b/b^5
noncomputable def centerE (a b : ℝ) := a/b

def residual (a b : ℝ) := (1-a)*b^6*(1+b+b^2)-a*(1+a)*b^5+a^2

private theorem lower_positive {b : ℝ} (hb : 0 < b) : 0 < residual (1/2) b := by
  by_cases small : b ≤ 3/4
  · have bound : b^5 ≤ (3/4 : ℝ)^5 := by gcongr
    have pos : 0 ≤ (1-(1/2 : ℝ))*b^6*(1+b+b^2) := by positivity
    unfold residual
    nlinarith
  · have h : (3/4 : ℝ) ≤ b := by linarith
    have h2 : (3/4 : ℝ)^2 ≤ b^2 := by gcongr
    have h3 : (3/4 : ℝ)^3 ≤ b^3 := by gcongr
    have positive : 0 < (b+b^2+b^3)/2-3/4 := by linarith
    have eq : residual (1/2) b = b^5*((b+b^2+b^3)/2-3/4)+1/4 := by unfold residual; ring
    rw [eq]
    positivity

theorem root (k : ℤ) : ∃ a : ℝ, 1/2 < a ∧ a < 1 ∧ residual a (a^k) = 0 := by
  let h (a : ℝ) := residual a (a^k)
  have power : ContinuousOn (fun a : ℝ => a^k) (Set.Icc (1/2) 1) :=
    continuousOn_id.zpow₀ k (fun t ht => Or.inl (by change t ≠ 0; linarith [ht.1]))
  have cont : ContinuousOn h (Set.Icc (1/2) 1) := by
    dsimp [h,residual]
    fun_prop (disch := assumption)
  have lo : 0 < h (1/2) := lower_positive (zpow_pos (by norm_num) _)
  have hi : h 1 = -1 := by simp [h,residual]
  obtain ⟨a,interval,zero⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 1) cont
    (show (0 : ℝ) ∈ Set.Icc (h 1) (h (1/2)) from ⟨by linarith,lo.le⟩)
  refine ⟨a,lt_of_le_of_ne interval.1 ?_,lt_of_le_of_ne interval.2 ?_,zero⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- A single parameter window contains a root at every positive exponent from 100 on. -/
theorem positive_window (n : ℕ) (hn : 100 ≤ n) : ∃ a : ℝ,
    9985/10000 ≤ a ∧ a < 1 ∧ 8699/10000 ≤ a^n ∧ a^n ≤ 8714/10000 ∧ residual a (a^n) = 0 := by
  let c : ℝ := 9985/10000
  let lo : ℝ := 8699/10000
  let hi : ℝ := 8714/10000
  have cn : c^n ≤ lo := (pow_le_pow_of_le_one (by norm_num [c]) (by norm_num [c]) hn).trans
    (by norm_num [c,lo] : c^100 ≤ lo)
  have span := intermediate_value_Icc (by norm_num [c] : c ≤ 1) (continuous_id.pow n).continuousOn
  obtain ⟨l,hl,eqL⟩ := span (show lo ∈ Set.Icc (c^n) ((1:ℝ)^n) from ⟨cn,by norm_num [lo]⟩)
  obtain ⟨h,hh,eqH⟩ := span (show hi ∈ Set.Icc (c^n) ((1:ℝ)^n) from
    ⟨cn.trans (by norm_num [lo,hi]),by norm_num [hi]⟩)
  change l^n = lo at eqL
  change h^n = hi at eqH
  have lh : l ≤ h := by
    by_contra! bad
    have hnle := pow_le_pow_left₀ (by linarith [hh.1,show 0 < c by norm_num [c]]) bad.le n
    rw [eqL,eqH] at hnle
    norm_num [hi,lo] at hnle
  have cl : 0 ≤ c := by norm_num [c]
  have ll : 0 ≤ l := cl.trans hl.1
  have hh0 : 0 ≤ h := cl.trans hh.1
  have posL : 0 < residual l (l^n) := by
    rw [eqL]
    have small : c^2 ≤ l^2 := by gcongr; exact hl.1
    have big : l*(1+l)*lo^5 ≤ 1*(1+1)*lo^5 := by gcongr <;> exact hl.2
    have pos : 0 ≤ (1-l)*lo^6*(1+lo+lo^2) := by
      have := sub_nonneg.mpr hl.2
      dsimp [lo]; positivity
    have bound : 0 < c^2-1*(1+1)*lo^5 := by norm_num [c,lo]
    unfold residual; linarith only [small,big,pos,bound]
  have negH : residual h (h^n) < 0 := by
    rw [eqH]
    have big : h^2 ≤ (1:ℝ)^2 := by gcongr; exact hh.2
    have small : c*(1+c)*hi^5 ≤ h*(1+h)*hi^5 := by gcongr <;> exact hh.1
    have top : (1-h)*hi^6*(1+hi+hi^2) ≤ (1-c)*hi^6*(1+hi+hi^2) := by gcongr; exact hh.1
    have bound : (1-c)*hi^6*(1+hi+hi^2)-c*(1+c)*hi^5+1 < 0 := by norm_num [c,hi]
    unfold residual; linarith only [big,small,top,bound]
  have cont : ContinuousOn (fun a : ℝ => residual a (a^n)) (Set.Icc l h) := by
    unfold residual; fun_prop
  obtain ⟨a,ha,zero⟩ := intermediate_value_Icc' lh cont ⟨negH.le,posL.le⟩
  have lower := pow_le_pow_left₀ ll ha.1 n
  have upper := pow_le_pow_left₀ (ll.trans ha.1) ha.2 n
  rw [eqL] at lower
  rw [eqH] at upper
  refine ⟨a,hl.1.trans ha.1,lt_of_le_of_ne (ha.2.trans hh.2) ?_,lower,upper,zero⟩
  rintro rfl
  norm_num [hi] at upper

private noncomputable def affine (s d : ℝ) (hs : s ≠ 0) : Equiv.Perm ℝ where
  toFun t := s*t+d
  invFun t := (t-d)/s
  left_inv t := by field_simp; ring
  right_inv t := by field_simp; ring

noncomputable def action (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : F →* Equiv.Perm ℝ :=
  FreeGroup.lift fun i => if i = 0 then affine a 0 ha else affine b 1 hb

private theorem forward (s d t : ℝ) (hs : s ≠ 0) : affine s d hs t = s*t+d := rfl
private theorem backward (s d t : ℝ) (hs : s ≠ 0) : (affine s d hs)⁻¹ t = (t-d)/s := rfl

private theorem atX {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    action a b ha hb X = affine a 0 ha := rfl
private theorem atY {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    action a b ha hb Y = affine b 1 hb := rfl

private theorem word_coordinates {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    action a b ha hb r t - centerR a b = a*(t-centerR a b) ∧
    action a b ha hb e t - centerE a b = a*(t-centerE a b) ∧
    action a b ha hb f t = t/b + S3 b/a - S4 b/b := by
  rw [r_form,e_form,f_form]
  simp only [map_mul,map_one,map_inv,atX,atY,mul_inv_rev,inv_one,Equiv.Perm.mul_apply,
    pow_succ,pow_zero,Equiv.Perm.one_apply,forward,backward,centerR,centerE,S3,S4,S5]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem killed {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ)
    (slope : a^k = b) (zero : residual a b = 0) : action a b ha hb (powerCandidate k) = 1 := by
  ext t : 1
  rw [powerCandidate,map_mul,map_zpow,Equiv.Perm.mul_apply]
  let φ := action a b ha hb
  have rk := MovingColor.coordinate_zpow (fun t : ℝ => t - centerR a b) (φ r) ha
    (fun q => (word_coordinates ha hb q).1) k t
  change (φ r ^ k) t - centerR a b = _ at rk
  rw [slope] at rk
  rw [(word_coordinates ha hb _).2.2]
  change (φ r ^ k) t / b + S3 b / a - S4 b / b = t
  rw [show (φ r ^ k) t = b*(t-centerR a b)+centerR a b by linarith]
  unfold centerR S5 S4 S3
  field_simp
  unfold residual at zero
  linarith only [zero]

private theorem unique_coordinate {a t c v : ℝ} (ha : a < 1) (eq : v-c = a*(t-c)) :
    v = t ↔ t = c := by
  constructor
  · rintro rfl
    have cross : (1-a)*(v-c) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp cross).resolve_left (sub_ne_zero.mpr ha.ne'))
  · rintro rfl; linarith

/-- At every integer exponent there is an action killing the candidate in which the two
words have unique, strictly ordered fixed coordinates. -/
theorem tracking (k : ℤ) : ∃ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
    1/2 < a ∧ a < 1 ∧ b = a^k ∧ action a b ha.ne' hb.ne' (powerCandidate k) = 1 ∧
    centerE a b < centerR a b ∧
    (∀ t, action a b ha.ne' hb.ne' r t = t ↔ t = centerR a b) ∧
    (∀ t, action a b ha.ne' hb.ne' e t = t ↔ t = centerE a b) := by
  obtain ⟨a,lo,hi,zero⟩ := root k
  let b := a^k
  have ha : 0 < a := by linarith
  have hb : 0 < b := zpow_pos ha k
  refine ⟨a,b,ha,hb,lo,hi,rfl,killed ha.ne' hb.ne' k rfl zero,?_,?_,?_⟩
  · have gap : centerR a b-centerE a b = a*(1+b+b^2+b^3)/b^5 := by
      unfold centerR centerE S5 S4 S3
      field_simp
      ring
    exact sub_pos.mp (gap ▸ (by positivity))
  · exact fun t => unique_coordinate hi (word_coordinates ha.ne' hb.ne' t).1
  · exact fun t => unique_coordinate hi (word_coordinates ha.ne' hb.ne' t).2.1

/-- A word whose affine map sends zero to the fixed coordinate for the exit (j=1)
or for the starting row (j=5). -/
def frame (k : ℤ) (j : ℕ) : F := X*((X^k)^j)⁻¹*Y^j

def shift (k : ℤ) : F := frame k 5 * (frame k 1)⁻¹

private theorem frames {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ) (slope : a^k = b)
    (t : ℝ) : action a b ha hb (frame k 5) t = a*t+centerR a b ∧
               action a b ha hb (frame k 1) t = a*t+centerE a b := by
  have scale : (affine a 0 ha)^k = affine b 0 hb := by
    ext q : 1
    have eq := MovingColor.coordinate_zpow id (affine a 0 ha) ha
      (fun u => by simp [forward]) k q
    simpa [slope,forward] using eq
  simp only [frame,map_mul,map_inv,map_pow,map_zpow,atX,atY,scale]
  simp only [pow_succ,pow_zero,mul_inv_rev,inv_one,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,
    forward,backward,centerR,centerE,S5,S4,S3]
  constructor <;> field_simp <;> ring

/-- The translation aligning the centers actually comes from a word in the generators. -/
theorem shift_coordinate {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ) (slope : a^k = b)
    (t : ℝ) :
    action a b ha hb (shift k) t = t+centerR a b-centerE a b := by
  let φ := action a b ha hb
  let q := (φ (frame k 1)).symm t
  have old := (frames ha hb k slope q).2
  have ht : φ (frame k 1) q = t := Equiv.apply_symm_apply _ _
  change φ (frame k 1) q = _ at old
  rw [ht] at old
  change φ (frame k 5 * (frame k 1)⁻¹) t = _
  rw [map_mul,map_inv,Equiv.Perm.mul_apply]
  change φ (frame k 5) q = _
  rw [(frames ha hb k slope q).1]
  linarith

theorem shift_conjugates {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ) (slope : a^k = b) :
    let φ := action a b ha hb
    φ (shift k) * φ e * (φ (shift k))⁻¹ = φ r := by
  let φ := action a b ha hb
  suffices h : φ (shift k) * φ e = φ r * φ (shift k) by
    change φ (shift k) * φ e * (φ (shift k))⁻¹ = φ r
    rw [h,mul_assoc,mul_inv_cancel,mul_one]
  ext q : 1
  simp only [Equiv.Perm.mul_apply]
  have er := (word_coordinates ha hb q).2.1
  have rr := (word_coordinates ha hb (φ (shift k) q)).1
  change φ e q - _ = _ at er
  change φ r (φ (shift k) q) - _ = a*(φ (shift k) q-_) at rr
  have step := shift_coordinate ha hb k slope q
  change φ (shift k) q = _ at step
  rw [step] at rr
  rw [shift_coordinate ha hb k slope,step]
  linarith

/-- Conjugate each word back to the fiber above zero for a comparison of colors there. -/
def loopAtZero (k : ℤ) (j : ℕ) (w : F) := (frame k j)⁻¹*w*frame k j

private theorem loop_scale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ) (slope : a^k = b) :
    let φ := action a b ha hb
    φ (loopAtZero k 5 r) = affine a 0 ha ∧ φ (loopAtZero k 1 e) = affine a 0 ha := by
  let φ := action a b ha hb
  have aligned (j : ℕ) (w : F) (c : ℝ) (fr : ∀ t, φ (frame k j) t = a*t+c)
      (centered : ∀ t, φ w t-c = a*(t-c)) : φ (loopAtZero k j w) = affine a 0 ha := by
    have eq : φ w * φ (frame k j) = φ (frame k j) * affine a 0 ha := by
      ext t : 1
      simp only [Equiv.Perm.mul_apply,fr,forward]
      have h := centered (a*t+c)
      linarith
    rw [loopAtZero,map_mul,map_mul,map_inv,mul_assoc,eq]
    group
  exact ⟨aligned 5 r (centerR a b) (fun t => (frames ha hb k slope t).1)
    (fun t => (word_coordinates ha hb t).1),
    aligned 1 e (centerE a b) (fun t => (frames ha hb k slope t).2)
    (fun t => (word_coordinates ha hb t).2.1)⟩

theorem loops_fix_origin {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℤ) (slope : a^k = b) :
    action a b ha hb (loopAtZero k 5 r) 0 = 0 ∧ action a b ha hb (loopAtZero k 1 e) 0 = 0 := by
  obtain ⟨rr,ee⟩ := loop_scale ha hb k slope
  simp [rr,ee,forward]

private theorem fixed_color {a : ℝ} (ha : a < 1) (g : Equiv.Perm (ℝ × Bool))
    (coord : ∀ p, (g p).1 = a*p.1) : (∃ p, g p = p) ↔ (g (0,false)).2 = false := by
  have base : (g (0,false)).1 = 0 := by simp [coord]
  constructor
  · rintro ⟨⟨t,b⟩,hp⟩
    have eq := coord (t,b)
    rw [hp] at eq
    have zero : (1-a)*t = 0 := by dsimp at eq; linarith
    have ht := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ha.ne')
    subst t
    cases b with
    | false => exact congrArg Prod.snd hp
    | true =>
      cases h : (g (0,false)).2 with
      | false => rfl
      | true =>
        have bad := g.injective ((Prod.ext base h).trans hp.symm)
        cases bad
  · intro h
    exact ⟨(0,false),Prod.ext base h⟩

private theorem fixed_under_conjugacy {P : Type*} {v w : Equiv.Perm P} (h : IsConj v w) :
    (∃ p, v p = p) ↔ ∃ q, w q = q := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  rw [← hg]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨g p,by change g (v (g.symm (g p))) = _; rw [g.symm_apply_apply,hp]⟩
  · rintro ⟨q,hq⟩
    refine ⟨g.symm q,g.injective ?_⟩
    exact hq.trans (g.apply_symm_apply q).symm

/-- A lift acting trivially on the candidate only needs two color readings at one point.
If the readings differ, the right-hand segment is impossible. -/
theorem same_color_necessary {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hi : a < 1)
    (k : ℤ) (slope : a^k = b) (χ : F →* Equiv.Perm (ℝ × Bool))
    (covers : ∀ w p, (χ w p).1 = action a b ha hb w p.1) (killed : χ (powerCandidate k) = 1)
    (right : Matches (powerCandidate k) r e) :
    (χ (loopAtZero k 5 r) (0,false)).2 = (χ (loopAtZero k 1 e) (0,false)).2 := by
  have h := central_image_test (power_left k) right χ (fun w => killed ▸ Commute.one_left (χ w))
  have rotate (j : ℕ) (w : F) : IsConj (χ w) (χ (loopAtZero k j w)) := by
    apply isConj_iff.mpr
    exact ⟨(χ (frame k j))⁻¹,by simp [loopAtZero]⟩
  have eq := fixed_under_conjugacy (((rotate 5 r).symm.trans h).trans (rotate 1 e))
  obtain ⟨rr,ee⟩ := loop_scale ha hb k slope
  have coord (j : ℕ) (w : F) (scale : action a b ha hb (loopAtZero k j w) = affine a 0 ha)
      (p : ℝ × Bool) : (χ (loopAtZero k j w) p).1 = a*p.1 := by rw [covers,scale,forward,add_zero]
  have bits := (fixed_color hi _ (coord 5 r rr)).symm.trans (eq.trans (fixed_color hi _ (coord 1 e ee)))
  cases hr : (χ (loopAtZero k 5 r) (0,false)).2 <;>
    cases he : (χ (loopAtZero k 1 e) (0,false)).2 <;> simp_all

theorem anchor : residual (3/4) 1 = 0 ∧ centerR (3/4) 1 = 15/4 ∧ centerE (3/4) 1 = 3/4 := by
  norm_num [residual,centerR,centerE,S5,S4,S3]

theorem original_readings :
    FirstExcursion.action (loopAtZero 0 5 r) (0,false) = (0,true) ∧
    FirstExcursion.action (loopAtZero 0 1 e) (0,false) = (0,false) := by decide +kernel

open Lean in
run_cmd do
  for name in [``positive_window, ``tracking, ``shift_conjugates, ``same_color_necessary, ``anchor, ``original_readings] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"

end AK3.Lift.MovingAffine
