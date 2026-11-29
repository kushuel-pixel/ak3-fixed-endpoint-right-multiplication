import AK3LiftCubicCover
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Three small permutation actions for cubic corrections. In each action A and
the target are disjoint 3-cycles, so the same test works for any ordering
of the correction factors. -/
namespace AK3.Lift.ThreeCycles

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx)
open CubicCover (correction)

abbrev Perm := Equiv.Perm (Fin 8)
private abbrev cyc (l : List (Fin 8)) : Perm := l.formPerm

private structure Data where
  x : Perm
  y : Perm
  source : Perm
  target : Perm
  endpointPower : ℕ

-- Extra points are fixed when the action uses fewer than eight.
private def rows : Fin 3 → Data := ![
  ⟨cyc [0,2,5] * cyc [1,4] * cyc [3,6], cyc [0,1,2,3,4,5,6], cyc [0,5,1], cyc [2,4,6], 3⟩,
  ⟨cyc [0,2,5,1,3,6,4,7], cyc [0,1,2] * cyc [3,4,5], cyc [0,1,2], cyc [3,4,5], 4⟩,
  ⟨cyc [0,1,3,5,2,4], cyc [0,1,2] * cyc [3,4,5], cyc [0,2,1], cyc [3,4,5], 2⟩]

def action (d : Fin 3) : F →* Perm := FreeGroup.lift fun i => if i = 0 then (rows d).x else (rows d).y
def source (d : Fin 3) : Perm := (rows d).source
def target (d : Fin 3) : Perm := (rows d).target

def endpointPower (d : Fin 3) : ℕ := (rows d).endpointPower

theorem readings (d : Fin 3) :
    action d dx = source d ∧ (source d)^3 = 1 ∧ (target d)^3 = 1 ∧
    Commute (source d) (target d) ∧ action d (powerCandidate 6) * ((source d)^d.val * target d) = 1 ∧
    (action d e)^(endpointPower d) = 1 ∧ (action d r)^(endpointPower d) ≠ 1 := by
  unfold Commute SemiconjBy
  fin_cases d <;> decide +kernel

private theorem apart (d : Fin 3) : ¬ IsConj (action d r) (action d e) := by
  intro h
  obtain ⟨_,_,_,_,_,he,hr⟩ := readings d
  exact hr (isConj_one_right.mp (he ▸ h.symm.pow (endpointPower d)))

private theorem reduce {a : Perm} (period : a^3 = 1) (z : ℤ) {n : ℤ} (hz : z % 3 = n) :
    a^z = a^n := by
  rw [zpow_eq_zpow_emod' z period]
  exact congrArg (fun v : ℤ => a^v) hz

/-- With the row selected by the outer sum, transporting the inner power to
the target is exactly the identity test, for any given conjugator. -/
theorem killed_iff (d : Fin 3) (g : F) (i j l : ℤ) (hd : (i+l) % 3 = d.val) :
    action d (powerCandidate 6 * correction g i j l) = 1 ↔
    action d g * (source d)^j * (action d g)⁻¹ = target d := by
  obtain ⟨ha,hper,_,comm,base,_,_⟩ := readings d
  have placed : action d (powerCandidate 6) * ((source d)^i * target d * (source d)^l) = 1 := by
    rw [mul_assoc ((source d)^i), ← (comm.zpow_left l).eq, ← mul_assoc ((source d)^i), ← zpow_add,
      reduce hper (i+l) hd,zpow_natCast]
    exact base
  simp only [correction,map_mul,map_inv,map_zpow,ha]
  constructor
  · intro h
    exact mul_left_cancel (mul_right_cancel (mul_left_cancel (h.trans placed.symm)))
  · intro h
    rwa [h]

theorem generator_y_misses (d : Fin 3) :
    action d Y * source d * (action d Y)⁻¹ ≠ target d := by
  fin_cases d <;> decide +kernel

/-- A conjugate may contribute to the source cycle, the target, or its inverse. -/
inductive Track | source | forward | reverse deriving DecidableEq

def seed : Track → F
  | .source => 1
  | .forward => Y * X^4 * (Y^2)⁻¹ * X⁻¹ * Y⁻¹ * X^4
  | .reverse => Y * X⁻¹ * (Y^3)⁻¹ * (X^2)⁻¹ * Y * X⁻¹ * Y * X

def Track.cycle (s : Track) (d : Fin 3) : Perm :=
  match s with
  | .source => ThreeCycles.source d
  | .forward => target d
  | .reverse => (target d)⁻¹

theorem seed_readings (d : Fin 3) (s : Track) :
    action d (seed s) * source d * (action d (seed s))⁻¹ = s.cycle d := by
  cases s <;> fin_cases d <;> decide +kernel

structure Factor where
  conjugator : F
  exponent : ℤ
  track : Track

def Factor.word (v : Factor) : F := v.conjugator * dx^v.exponent * v.conjugator⁻¹
def Factor.matches (v : Factor) (d : Fin 3) : Prop :=
  action d v.conjugator * source d * (action d v.conjugator)⁻¹ = v.track.cycle d

def Factor.outer (v : Factor) : ℤ := if v.track = .source then v.exponent else 0

def Factor.inner (v : Factor) : ℤ :=
  match v.track with
  | .source => 0
  | .forward => v.exponent
  | .reverse => -v.exponent

private theorem factor_value (v : Factor) (d : Fin 3) (h : v.matches d) :
    action d v.word = (source d)^v.outer * (target d)^v.inner := by
  rw [Factor.word,map_mul,map_mul,map_inv,map_zpow,(readings d).1,← conj_zpow]
  change action d v.conjugator * source d * (action d v.conjugator)⁻¹ = v.track.cycle d at h
  rw [h]
  cases v with
  | mk g k s => cases s <;> simp [Track.cycle,Factor.outer,Factor.inner]

private theorem product_value (vs : List Factor) (d : Fin 3) (h : ∀ v ∈ vs, v.matches d) :
    action d (vs.map Factor.word).prod =
      (source d)^(vs.map Factor.outer).sum * (target d)^(vs.map Factor.inner).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,map_mul,zpow_add]
    rw [factor_value v d (h v (by simp)), ih (fun w hw => h w (by simp [hw]))]
    have comm := (((readings d).2.2.2.1.zpow_left (vs.map Factor.outer).sum).zpow_right v.inner).eq
    simp only [mul_assoc]
    rw [← mul_assoc ((target d)^v.inner), ← comm, mul_assoc]

private def digit (z : ℤ) : Fin 3 := ⟨(z % 3).toNat,by omega⟩

private theorem digit_val (z : ℤ) : ((digit z).val : ℤ) = z % 3 := Int.toNat_of_nonneg (by omega)

private theorem xsquare_misses (d p q : Fin 3) :
    let z := (source d)^p.val * action d (X^2) * (source d)^q.val
    z * source d * z⁻¹ ≠ target d ∧ z * source d * z⁻¹ ≠ (target d)⁻¹ := by
  fin_cases d <;> fin_cases p <;> fin_cases q <;> decide +kernel

/-- Every conjugator transporting the source cycle in either direction lies
outside the earlier double coset of x² in the quotient by A³. -/
theorem outside_xsquare (d : Fin 3) (g : F)
    (hit : action d g * source d * (action d g)⁻¹ = target d ∨
      action d g * source d * (action d g)⁻¹ = (target d)⁻¹) (p q : ℤ) :
    rowProjection (dx^(3 : ℕ)) g ≠ rowProjection (dx^(3 : ℕ)) (dx^p * X^2 * dx^q) := by
  intro same
  obtain ⟨ha,per,_⟩ := readings d
  have kernel : rowNormal (dx^(3 : ℕ)) ≤ (action d).ker := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (by change action d (dx^3) = 1; rwa [map_pow,ha]))
  have eq := congrArg (QuotientGroup.lift _ (action d) kernel) same
  change action d g = action d (dx^p * X^2 * dx^q) at eq
  rw [map_mul,map_mul,map_zpow,map_zpow,ha,reduce per p (digit_val p).symm,
    reduce per q (digit_val q).symm,zpow_natCast,zpow_natCast] at eq
  rw [eq] at hit
  have miss := xsquare_misses d (digit p) (digit q)
  exact hit.elim miss.1 miss.2

private theorem cycle_table (d a b : Fin 3) :
    action d (powerCandidate 6) * ((source d)^a.val * (target d)^b.val) = 1 ↔
      a.val = d.val ∧ b.val = 1 := by
  fin_cases d <;> fin_cases a <;> fin_cases b <;> decide +kernel

/-- Exact scope of the chosen action for a product whose factors have been classified. -/
theorem product_test_iff (d : Fin 3) (vs : List Factor) (h : ∀ v ∈ vs, v.matches d) :
    action d (powerCandidate 6 * (vs.map Factor.word).prod) = 1 ↔
      (vs.map Factor.outer).sum % 3 = d.val ∧ (vs.map Factor.inner).sum % 3 = 1 := by
  let m := (vs.map Factor.outer).sum
  let n := (vs.map Factor.inner).sum
  obtain ⟨_,ha,hb,_⟩ := readings d
  rw [map_mul,product_value vs d h,reduce ha m (digit_val m).symm,reduce hb n (digit_val n).symm,
    zpow_natCast,zpow_natCast,cycle_table]
  have hm := digit_val m
  have hn := digit_val n
  change _ ↔ m % 3 = _ ∧ n % 3 = _
  omega

private theorem product_mem (vs : List Factor) : (vs.map Factor.word).prod ∈ rowNormal dx := by
  apply Subgroup.list_prod_mem
  intro w hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
  exact Subgroup.Normal.conj_mem (H := rowNormal dx) inferInstance _
    ((rowNormal dx).zpow_mem (Subgroup.subset_normalClosure (Set.mem_singleton _)) _) _

/-- A successful one-row test also excludes all corrections congruent modulo A³. -/
theorem excludes_conjugator (d : Fin 3) (g : F) (i j l : ℤ) (hd : (i+l) % 3 = d.val)
    (hit : action d g * (source d)^j * (action d g)⁻¹ = target d) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction g i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  have mem := product_mem [⟨1,i,.source⟩,⟨g,j,.forward⟩,⟨1,l,.source⟩]
  apply CubicCover.of_separating_action (action d) 6 _ ((readings d).1 ▸ (readings d).2.1)
    ((killed_iff d g i j l hd).mpr hit) (apart d) same
  simpa [correction,Factor.word,mul_assoc] using mem

/-- The conjugators may differ from factor to factor. Choose just one row
from the total source exponent; the signed target total must be one modulo three. -/
theorem excludes_product (d : Fin 3) (vs : List Factor)
    (h : ∀ v ∈ vs, v.matches d) (outer : (vs.map Factor.outer).sum % 3 = d.val)
    (inner : (vs.map Factor.inner).sum % 3 = 1) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (vs.map Factor.word).prod) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  exact CubicCover.of_separating_action (action d) 6 (product_mem vs)
    ((readings d).1 ▸ (readings d).2.1) ((product_test_iff d vs h).mpr ⟨outer,inner⟩) (apart d) same

/-- One concrete word for each sign works for every outer pair. -/
theorem seed_band (i j l : ℤ) (hj : j % 3 ≠ 0) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ))
      (correction (seed (if j % 3 = 1 then .forward else .reverse)) i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  let d := digit (i+l)
  have hd := (digit_val (i+l)).symm
  let s : Track := if j % 3 = 1 then .forward else .reverse
  let vs : List Factor := [⟨1,i,.source⟩,⟨seed s,j,s⟩,⟨1,l,.source⟩]
  have hs : s = .forward ∨ s = .reverse := by by_cases h : j%3 = 1 <;> simp [s,h]
  apply excludes_product d vs
  · intro v hv
    simp only [vs,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact seed_readings d .source
    · exact seed_readings d s
    · exact seed_readings d .source
  · rcases hs with h | h <;> simpa [vs,Factor.outer,h] using hd
  · by_cases h : j%3 = 1
    · simp [vs,s,h,Factor.inner]
    · simp [vs,s,h,Factor.inner]
      omega
  · simpa [vs,Factor.word,correction,mul_assoc,s] using same

/-- Insertions of arbitrary 840th powers inside the conjugators are invisible
to all three tests. -/
theorem power_invisible (d : Fin 3) (w : F) : action d (w^840) = 1 := by
  rw [map_pow,← orderOf_dvd_iff_pow_eq_one,← Equiv.Perm.lcm_cycleType,Multiset.lcm_dvd]
  intro k hk
  have lower := Equiv.Perm.two_le_of_mem_cycleType hk
  have upper := (Equiv.Perm.le_card_support_of_mem_cycleType hk).trans (Finset.card_le_univ _)
  simp only [Fintype.card_fin] at upper
  interval_cases k <;> decide

open Lean in
run_cmd do
  for n in [``readings,``killed_iff,``generator_y_misses,``seed_readings,
      ``outside_xsquare,``product_test_iff,``excludes_conjugator,``excludes_product,``seed_band,``power_invisible] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.ThreeCycles
