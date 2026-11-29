import AK3LiftExitRow
import Mathlib.GroupTheory.Perm.List

/-! Two simultaneous restrictions on the same intermediate word. -/
namespace AK3.Lift.MiddleWord
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.SSeven.Endpoint
open AK3.Class31Entry (flip)

private theorem ex_e : ex e = 1 := by decide +kernel
private theorem ey_e : ey e = 0 := by decide +kernel

theorem left_height {u : F} (left : Matches r f u) : ey u = -1 ∨ ey u = 1 := by
  have hr : yExp r = 1 := by change ey r = 0; exact ey_r
  obtain ⟨neg,h⟩ := matches_in_image yExp hr left
  have eq := congrArg Multiplicative.toAdd (isConj_iff_eq.mp h)
  change ey (Class31Entry.flip f neg) = ey u at eq
  cases neg
  · exact Or.inl (eq.symm.trans ey_f)
  · change ey f⁻¹ = ey u at eq
    rw [ey_inv,ey_f] at eq
    exact Or.inr (by omega)

private def degree (u : F) : F →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (ey u * ex w - ex u * ey w)
  map_one' := by change ey u * 0 - ex u * 0 = 0; ring
  map_mul' a b := by
    change ey u * ex (a*b) - ex u * ey (a*b) =
      (ey u * ex a - ex u * ey a) + (ey u * ex b - ex u * ey b)
    rw [ex_mul,ey_mul]; ring

/-- Once the left match holds, the right match can only use r with its
original orientation. This uses the abelianization of the quotient by u. -/
theorem right_iff_conj {u : F} (left : Matches r f u) :
    Matches u r e ↔ IsConj (rowProjection u r) (rowProjection u e) := by
  refine ⟨?_,fun h => ⟨false,h⟩⟩
  rintro ⟨neg,h⟩
  cases neg
  · exact h
  · have killed : degree u u = 1 := by change ey u * ex u - ex u * ey u = 0; ring
    let lift := QuotientGroup.lift (rowNormal u) (degree u)
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr killed))
    have eq := congrArg Multiplicative.toAdd (isConj_iff_eq.mp (lift.map_isConj h))
    change ey u * ex r⁻¹ - ex u * ey r⁻¹ = ey u * ex e - ex u * ey e at eq
    rw [ex_inv,ey_inv,ex_r,ey_r,ex_e,ey_e] at eq
    have height := left_height left
    simp only [mul_neg,mul_one,neg_zero,mul_zero,sub_zero] at eq
    omega

def heightCorrection {G : Type*} [Group G] (φ : F →* G) (u : F)
    (central : ∀ w, Commute (φ u) (φ w)) : F →* G where
    toFun := fun w => φ w * (φ u)^(-(ey u) * ey w)
    map_one' := by change φ 1 * (φ u)^(-(ey u)*0) = 1; simp
    map_mul' := by
      intro a b
      change φ (a*b) * (φ u)^(-(ey u)*ey (a*b)) =
        (φ a * (φ u)^(-(ey u)*ey a)) * (φ b * (φ u)^(-(ey u)*ey b))
      rw [map_mul,ey_mul,mul_add,zpow_add]
      have comm := ((central b).zpow_left (-(ey u)*ey a)).eq
      simp only [mul_assoc]
      rw [← mul_assoc (φ b),← comm,mul_assoc]

private theorem transfer_from_killed {G : Type*} [Group G] {u : F}
    (height : ey u = -1 ∨ ey u = 1) (φ : F →* G) (central : ∀ w, Commute (φ u) (φ w))
    (test : ∀ ψ : F →* G, ψ u = 1 → IsConj (ψ r) (ψ e)) : IsConj (φ r) (φ e) := by
  let ψ := heightCorrection φ u central
  have exponent : -(ey u)*ey u = -1 := by rcases height with h|h <;> rw [h] <;> decide
  have killed : ψ u = 1 := by
    change φ u * (φ u)^(-(ey u)*ey u) = 1
    rw [exponent,zpow_neg_one,mul_inv_cancel]
  have h := test ψ killed
  change IsConj (φ r * (φ u)^(-(ey u)*ey r)) (φ e * (φ u)^(-(ey u)*ey e)) at h
  simpa only [ey_r,ey_e,mul_zero,zpow_zero,mul_one] using h

/-- Centralizing the image of u is enough to test the original orientation. -/
theorem central_image_test {G : Type*} [Group G] {u : F}
    (left : Matches r f u) (right : Matches u r e) (φ : F →* G)
    (central : ∀ w, Commute (φ u) (φ w)) : IsConj (φ r) (φ e) := by
  apply transfer_from_killed (left_height left) φ central
  intro ψ killed
  let lift := QuotientGroup.lift (rowNormal u) ψ
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr killed))
  exact lift.map_isConj ((right_iff_conj left).mp right)

open FirstExcursion in
theorem fails_to_commute {u : F} (left : Matches r f u) (right : Matches u r e) :
    ¬ ∀ w, Commute (action u) (action w) := by
  intro central
  obtain ⟨g,hg⟩ := isConj_iff.mp (central_image_test left right action central)
  exact r_no_fixed ((fixed_conj g _).mp (hg.symm ▸ e_has_fixed))

open FirstExcursion in
theorem fails_one_generator {u : F} (left : Matches r f u) (right : Matches u r e) :
    ¬ Commute (action u) (action X) ∨ ¬ Commute (action u) (action Y) := by
  classical
  by_contra! both
  apply fails_to_commute left right
  intro w
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_right _
  | of i => fin_cases i <;> first | exact both.1 | exact both.2
  | inv_of i ih => rw [map_inv]; exact ih.inv_right
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb

def powerCandidate (k : ℤ) : F := f*r^k
def cyclicCandidate (k : ℤ) : F := X^k*Y⁻¹

private theorem killed_self (v : F) : rowProjection v v = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton v))

theorem power_left (k : ℤ) : Matches r f (powerCandidate k) := by
  refine ⟨false,?_⟩
  change IsConj (rowProjection r f) (rowProjection r (f*r^k))
  rw [map_mul,map_zpow,killed_self,one_zpow,mul_one]

theorem cyclic_right (k : ℤ) : Matches (cyclicCandidate k) r e := by
  let π := rowProjection (cyclicCandidate k)
  have h := killed_self (cyclicCandidate k)
  change π (X^k*Y⁻¹) = 1 at h
  rw [map_mul,map_zpow,map_inv,mul_inv_eq_one] at h
  have eq : π r = π e := by
    rw [r_form,e_form]; simp only [map_mul,map_pow,map_inv,← h]; group
  exact ⟨false,eq ▸ IsConj.refl _⟩

private theorem power_identity_iff {G : Type*} [Group G] {a b : G} (h : IsConj a b) (m : ℕ) :
    a^m = 1 ↔ b^m = 1 := by
  obtain ⟨g,eq⟩ := isConj_iff.mp (h.pow m)
  rw [← eq]; constructor
  · intro one; rw [one,mul_one,mul_inv_cancel]
  · intro one
    calc
      _ = g⁻¹ * (g * a^m * g⁻¹) * g := by group
      _ = 1 := by rw [one]; group

private abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)
private def actionOf {n : ℕ} (x y : Permutation n) : F →* Permutation n :=
  FreeGroup.lift (fun i => if i = 0 then x else y)

private def leftProbe : F →* Permutation 7 :=
  actionOf [0,1,2].formPerm ([0,1].formPerm * [2,3,4,5,6].formPerm)

/-- Every candidate X^k Y⁻¹ passes the right test and fails the left one. -/
theorem cyclic_not_left (k : ℤ) : ¬ Matches r f (cyclicCandidate k) := by
  intro left
  obtain ⟨neg,conj⟩ := matches_in_image leftProbe (by decide +kernel) left
  have src (m : ℕ) : (leftProbe f)^m = 1 ↔ (leftProbe (cyclicCandidate k))^m = 1 := by
    cases neg
    · exact power_identity_iff conj m
    · have hm := power_identity_iff conj m
      simpa only [Class31Entry.flip,ite_true,map_inv,inv_pow,inv_eq_one] using hm
  have x3 : (leftProbe X)^3 = 1 := by decide +kernel
  have reduce : leftProbe (cyclicCandidate k) = (leftProbe X)^(k%3) * (leftProbe Y)⁻¹ := by
    rw [cyclicCandidate,map_mul,map_zpow,map_inv,zpow_eq_zpow_emod' k x3]
    rfl
  have rem : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases rem with h|h|h
  · have eq := (src 10).mpr (by rw [reduce,h]; decide +kernel)
    exact (by decide +kernel : (leftProbe f)^10 ≠ 1) eq
  all_goals
    have eq := (src 6).mpr (by rw [reduce,h]; decide +kernel)
    exact (by decide +kernel : (leftProbe f)^6 ≠ 1) eq


/-- One finite action and three numbers: the period of r used in the test,
the excluded residue, and a power distinguishing r from e. -/
private structure Probe where
  points : ℕ
  period : ℕ
  residue : ℕ
  power : ℕ
  x : Permutation points
  y : Permutation points

private def probes : List Probe := [
  ⟨9,2,1,2, [0,1,3,2,6,8,5,4].formPerm, [0,1,2].formPerm * [3,4,5,6,7,8].formPerm⟩,
  ⟨10,6,2,6, [0,2,7,1,3,8,9,6,4,5].formPerm, [0,1].formPerm * [2,3,4,5,6,7,8,9].formPerm⟩,
  ⟨9,7,2,7, [0,2,4,6,1,5,8,7,3].formPerm, [2,3,4,5,6,7,8].formPerm⟩,
  ⟨8,8,2,2, [0,1,7,4,5,6,3,2].formPerm, [1,2,3,4,5,6,7].formPerm⟩,
  ⟨9,9,1,9, [0,1,3,8,4,6,7,5,2].formPerm, [0,1,2,3,4,5,6,7,8].formPerm⟩,
  ⟨9,9,6,9, [1,3,6,7,2,5].formPerm * [4,8].formPerm, [0,1,2].formPerm * [3,4,5].formPerm * [6,7,8].formPerm⟩,
  ⟨9,9,7,3, [0,1,2,3,7,8,6,4,5].formPerm, [0,1,2,3,4,5,6,7,8].formPerm⟩,
  ⟨10,10,6,10, [0,3,1,6,7,4,9,5,2,8].formPerm, [1,2].formPerm * [3,4,5].formPerm * [6,7,8,9].formPerm⟩,
  ⟨8,15,4,3, [0,1,7,6,3,5,4].formPerm, [1,2,3,4,5,6,7].formPerm⟩,
  ⟨9,20,10,20, [0,2,8,7,5,1,6,4].formPerm, [2,3].formPerm * [4,5].formPerm * [6,7,8].formPerm⟩,
  ⟨10,30,12,10, [0,6,4,7,5,2,8].formPerm * [1,3].formPerm, [1,2].formPerm * [3,4,5].formPerm * [6,7,8,9].formPerm⟩]

private def Verified (c : Probe) : Prop :=
  let φ := actionOf c.x c.y
  (φ r)^c.period = 1 ∧ φ f * (φ r)^c.residue = 1 ∧
    ¬ ((φ r)^c.power = 1 ↔ (φ e)^c.power = 1)

private instance (c : Probe) : Decidable (Verified c) := by unfold Verified; infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem verified : ∀ c ∈ probes, Verified c := by
  unfold probes
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

/-- The modular sieve only records contradictions, not witnesses of reachability. -/
def survives (k : ℤ) : Bool := probes.all fun c => decide (k % c.period ≠ (c.residue : ℤ))

theorem power_sieve (k : ℤ) (right : Matches (powerCandidate k) r e) :
    k ≠ 0 ∧ survives k = true := by
  have oriented := (right_iff_conj (power_left k)).mp right
  constructor
  · rintro rfl
    have hn := (middle_word_detected right).2
    apply hn
    rw [powerCandidate,zpow_zero,mul_one]
    exact Subgroup.subset_normalClosure (Set.mem_singleton f)
  · apply List.all_eq_true.mpr
    intro c hc
    simp only [decide_eq_true_eq]
    intro rem
    let φ := actionOf c.x c.y
    obtain ⟨period,atResidue,separate⟩ := verified c hc
    have killed : φ (powerCandidate k) = 1 := by
      rw [powerCandidate,map_mul,map_zpow,zpow_eq_zpow_emod' k period,rem,zpow_natCast]
      exact atResidue
    let lift := QuotientGroup.lift (rowNormal (powerCandidate k)) φ
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr killed))
    exact separate (power_identity_iff (lift.map_isConj oriented) c.power)

private theorem no_small_residue {k : ℤ} (small : -21 ≤ k ∧ k ≤ 21) (nonzero : k ≠ 0) :
    survives k = false := by
  have check : ∀ i : Fin 43, (i.val:ℤ)-21 ≠ 0 → survives ((i.val:ℤ)-21) = false := by decide +kernel
  let i : Fin 43 := ⟨(k+21).toNat,by omega⟩
  have restore : (i.val:ℤ)-21 = k := by dsimp [i]; omega
  have checked := check i
  rw [restore] at checked
  exact checked nonzero

theorem small_powers_excluded {k : ℤ} (small : -21 ≤ k ∧ k ≤ 21) :
    ¬ Matches (powerCandidate k) r e := by
  intro right
  obtain ⟨nonzero,ok⟩ := power_sieve k right
  simp [no_small_residue small nonzero] at ok

theorem first_positive_survivor :
    survives 22 = true ∧ ∀ k : ℤ, 0 < k → k < 22 → survives k = false :=
  ⟨by decide +kernel,fun _ _ _ => no_small_residue (by omega) (by omega)⟩

theorem sieve_period (k : ℤ) : survives (k % 2520) = survives k := by
  have divides : ∀ c ∈ probes, (c.period : ℤ) ∣ 2520 := by
    unfold probes
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    decide +kernel
  apply Bool.eq_iff_iff.mpr
  simp only [survives,List.all_eq_true,decide_eq_true_eq]
  constructor <;> intro pass c hc <;> simpa only [Int.emod_emod_of_dvd k (divides c hc)] using pass c hc

set_option maxRecDepth 10000 in
theorem survivors_per_period : ((List.range 2520).countP (fun n => survives n)) = 144 := by decide +kernel

/-- When y has finite order, the same concrete conjugator works in every image killing f. -/
theorem conjugator_of_torsion_y {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1)
    (hy : IsOfFinOrder (φ Y)) :
    ((φ Y)^3)⁻¹ * φ r * (φ Y)^3 = φ e := by
  let lift := QuotientGroup.lift fNormal φ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hf))
  have inc := congrArg lift increment_image
  change φ (r⁻¹*e) = lift ((q Y)⁻¹) at inc
  rw [map_mul,map_inv,map_inv] at inc
  change (φ r)⁻¹*φ e = (φ Y)⁻¹ at inc
  have hr : φ r = φ e * φ Y := by
    calc
      φ r = φ r * (φ Y)⁻¹ * φ Y := by group
      _ = φ e * φ Y := by rw [← inc]; group
  have move := Crossing.exit_power_of_finite_order φ hf hy
  calc
    _ = ((φ Y)^3)⁻¹ * (φ e * (φ Y)^4) := by rw [hr]; group
    _ = φ e := by rw [move]; group

/-- All finite images killing f see the positive conjugacy despite the infinite two-color obstruction. -/
theorem finite_conj_at_zero {G : Type*} [Group G] [Finite G] (φ : F →* G) (hf : φ f = 1) :
    IsConj (φ r) (φ e) := by
  apply isConj_iff.mpr
  exact ⟨((φ Y)^3)⁻¹,by simpa only [inv_inv] using conjugator_of_torsion_y φ hf (isOfFinOrder_of_finite _)⟩

/-- A finite probe cannot separate the two final words if the middle word
and the power used to form it both commute with the image of every word. -/
theorem finite_conj_of_central_power {G : Type*} [Group G] [Finite G] {k : ℤ} (φ : F →* G)
    (middle : ∀ w, Commute (φ (powerCandidate k)) (φ w))
    (power : ∀ w, Commute ((φ r)^k) (φ w)) : IsConj (φ r) (φ e) := by
  have cancel : φ (powerCandidate k) * ((φ r)^k)⁻¹ = φ f := by simp [powerCandidate]
  apply transfer_from_killed (u := f) (Or.inl ey_f) φ _ finite_conj_at_zero
  intro w
  rw [← cancel]
  exact (middle w).mul_left (power w).inv_left

/-- For any bound on the size of the finite target groups, all multiples
of B! pass these necessary right-hand conjugacy tests simultaneously. -/
theorem bounded_finite_tests {G : Type*} [Group G] [Finite G] (B : ℕ) (t : ℤ)
    (size : Nat.card G ≤ B) (φ : F →* G)
    (central : ∀ w, Commute (φ (powerCandidate ((B.factorial : ℤ)*t))) (φ w)) :
    IsConj (φ r) (φ e) := by
  have period : (φ r)^B.factorial = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_natCard _).trans (Nat.dvd_factorial Nat.card_pos size))
  apply finite_conj_of_central_power φ central
  intro w
  rw [zpow_mul,zpow_natCast,period,one_zpow]
  exact Commute.one_left _

open Lean in
run_cmd do
  for n in [``left_height,``right_iff_conj,``central_image_test,``fails_one_generator,
      ``power_left,``cyclic_right,``cyclic_not_left,``power_sieve,
      ``small_powers_excluded,``first_positive_survivor,``sieve_period,``survivors_per_period,
      ``finite_conj_at_zero,``finite_conj_of_central_power,``bounded_finite_tests] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.MiddleWord
