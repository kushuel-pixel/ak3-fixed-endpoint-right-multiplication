import AK3LiftCubicTarget

/-! An affine action in characteristic three restricting conjugators in the fixed cubic quotient. -/
namespace AK3.Lift.CubicConjugators

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx)
open PackedMatrix CubicTarget

private abbrev T := Table 15 3
private instance : Fact (3 < base) := ⟨by decide⟩
private instance : Fact (15 * (3 * 3) < base) := ⟨by decide⟩

/-- Columns for multiplication by t in a polynomial basis over F₃.
The array encodes t⁻⁶ through t¹⁹, one base-three digit per coefficient. -/
private def powers : Array ℕ := #[2418626,4247792,1401100,4203300,1261063,3783189,
  1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,1594323,1783631,2323124,3967820,
  561184,1683552,2044757]

private def coord (w i : ℕ) := w / 3^i % 3

/-- The first fourteen coordinates store the vector; the last is the homogeneous coordinate. -/
private def affine (s : ℤ) (b : ℕ) : T := Table.from 15 3 fun i j =>
  if i < 14 then coord (if j = 14 then b else powers[((j : ℤ)+s+6).toNat]!) i
  else if j = 14 then 1 else 0

private def unit (s : ℤ) (b bi : ℕ) (h : affine s b * affine (-s) bi = 1 := by decide +kernel)
    (hi : affine (-s) bi * affine s b = 1 := by decide +kernel) : Tˣ :=
  ⟨affine s b,affine (-s) bi,h,hi⟩

private def rep : F →* Tˣ := FreeGroup.lift fun i =>
  if i = 0 then unit 1 0 0 else unit 6 1 4755574

private theorem read_r : (rep r).val = affine 1 3122267 := by decide +kernel
private theorem read_e : (rep e).val = affine 1 4443445 := by decide +kernel
private theorem read_a : (rep dx).val = affine 0 3304488 := by
  change (rep (X * r * X⁻¹ * r⁻¹)).val = _
  simp only [map_mul,Units.val_mul,read_r]
  decide +kernel

private theorem relations : rep cube = 1 ∧ rep middle = 1 := by
  constructor <;> apply Units.ext
  · change (rep (dx^3)).val = 1
    rw [map_pow,Units.val_pow_eq_pow_val,read_a]
    decide +kernel
  · decide +kernel

private def fromQ : Q →* Tˣ := QuotientGroup.lift _ rep (Subgroup.normalClosure_le_normal (by
  refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
  · exact relations.2
  · change rep ⁅cube,X⁆ = 1
    simp [map_commutatorElement,relations.1]
  · change rep ⁅cube,Y⁆ = 1
    simp [map_commutatorElement,relations.1]))

private theorem fromQ_project (w : F) : fromQ (CubicTarget.project w) = rep w := rfl

/-- Powers zero through twelve give the thirteen generators tested below. -/
def translated (i : Fin 13) : F := X^i.val * ⁅X,Y⁆ * (X^i.val)⁻¹

def translatedSubgroup : Subgroup F := Subgroup.closure (Set.range translated)

-- The row measures the coordinate sum minus the homogeneous coordinate.
private def measure : T := Table.from 15 3 fun i j => if i = 0 then (if j = 14 then 2 else 1) else 0
private def rPoint : T := Table.from 15 3 fun i j =>
  if j = 0 then (if i = 14 then 1 else coord 1129367 i) else 0
private def observer : T := Table.from 15 3 fun i j =>
  if i = 0 ∧ j < 14 then coord 3863167 j else 0

private theorem generators_fix : ∀ i : Fin 13, measure * (rep (translated i)).val = measure := by
  decide +kernel

/-- Words whose images preserve a row under right multiplication. -/
def rowStabilizer {M : Type*} [Monoid M] (rep : F →* Mˣ) (measure : M) : Subgroup F where
  carrier := {g | measure * (rep g).val = measure}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change measure * (rep g).val = measure at hg
    change measure * (rep h).val = measure at hh
    change measure * (rep (g*h)).val = measure
    rw [map_mul,Units.val_mul,← mul_assoc,hg,hh]
  inv_mem' := by
    intro g hg
    change measure * (rep g).val = measure at hg
    change measure * (rep g⁻¹).val = measure
    rw [map_inv]
    calc
      _ = (measure * (rep g).val) * ((rep g)⁻¹).val := by rw [hg]
      _ = measure := by simp [mul_assoc]

def plus {n : ℕ} (a b : Table n 3) := Table.from n 3 fun i j => entry 3 (atNat a.rows i) j + entry 3 (atNat b.rows i) j
theorem mat_plus {n : ℕ} (a b : Table n 3) : (plus a b).mat = a.mat + b.mat := by
  ext i j
  change read 3 (build n 3 (fun k l => entry 3 (atNat a.rows k) l + entry 3 (atNat b.rows k) l)) i j = read 3 a.rows i j + read 3 b.rows i j
  rw [read_build]
  simp only [atNat_fin, Nat.cast_add, PackedMatrix.read]

private theorem measure_readings :
    (rep r).val.mat * rPoint.mat = rPoint.mat ∧
    observer.mat * (rep e).val.mat = observer.mat + measure.mat ∧ measure.mat * rPoint.mat ≠ 0 := by
  rw [read_r,read_e,← mat_mul,← mat_mul,← mat_mul]
  refine ⟨congrArg Table.mat (by decide +kernel),?_,?_⟩
  · rw [← mat_plus]
    exact congrArg Table.mat (by decide +kernel)
  · intro h
    have bad := congrArg (fun a : Matrix (Fin 15) (Fin 15) (ZMod 3) => a 0 0) h
    exact (by decide +kernel : (measure * rPoint).mat 0 0 ≠ 0) bad

/-- A preserved row separates a fixed point of b from every fixed point of e. -/
theorem incompatible_readings {R : Type*} [Ring R] {g b e point measure observer : R}
    (fix : b*point = point) (observe : observer*e = observer+measure)
    (nonzero : measure*point ≠ 0) (stable : measure*g = measure) : g*b ≠ e*g := by
  intro eq
  have efix : e*(g*point) = g*point := by rw [← mul_assoc,← eq,mul_assoc,fix]
  have sum : observer*(g*point) + measure*(g*point) = observer*(g*point) := by
    rw [← add_mul,← observe,mul_assoc,efix]
  have zero : measure*(g*point) = 0 := add_left_cancel (sum.trans (add_zero _).symm)
  exact nonzero (by simpa only [← mul_assoc,stable] using zero)

set_option maxHeartbeats 2000000 in
/-- No word in the subgroup generated by the thirteen translations can conjugate r to e in Q. -/
theorem excludes_subgroup {g : F} (hg : g ∈ translatedSubgroup) : CubicTarget.project (g*r*g⁻¹) ≠ CubicTarget.project e := by
  have sub : translatedSubgroup ≤ rowStabilizer rep measure := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨i,rfl⟩; exact generators_fix i)
  have keep : measure * (rep g).val = measure := sub hg
  intro conj
  have read : rep (g*r*g⁻¹) = rep e := by simpa only [fromQ_project] using congrArg fromQ conj
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at read
  have eq := congrArg (fun u : Tˣ => u.val.mat) read
  simp only [Units.val_mul,mat_mul] at eq
  obtain ⟨fix,observe,nonzero⟩ := measure_readings
  have stable := congrArg Table.mat keep
  rw [mat_mul] at stable
  exact incompatible_readings (g := (rep g).val.mat) (b := (rep r).val.mat) (e := (rep e).val.mat)
    (point := rPoint.mat) (measure := measure.mat) (observer := observer.mat) fix observe nonzero stable eq

theorem excludes_commutator_powers (k : ℤ) : CubicTarget.project (⁅X,Y⁆^k * r * (⁅X,Y⁆^k)⁻¹) ≠ CubicTarget.project e := by
  apply excludes_subgroup
  apply translatedSubgroup.zpow_mem
  have h : translated 0 ∈ translatedSubgroup := Subgroup.subset_closure (Set.mem_range_self _)
  simpa [translated] using h

/-- The same subgroup is excluded for the conjugator of each individual inserted middle. -/
theorem excludes_lift_conjugator {c g : F} (same : rowProjection cube c = rowProjection cube v)
    (hg : g ∈ translatedSubgroup) : rowProjection (powerCandidate 6*c) (g*r*g⁻¹) ≠
      rowProjection (powerCandidate 6*c) e :=
  fun h => excludes_subgroup hg (witness_in_quotient same h)

/-- This single word conjugates the endpoints in every metabelian image of Q. -/
def trialWord : F := X^(-5 : ℤ) * Y^(-4 : ℤ) * X^(29 : ℤ)

private def hOne : F := Y⁻¹ * X^6
private def hFive : F := (Y^5)⁻¹ * X^30
private def turn (h : F) := X * h⁻¹ * X⁻¹

/-- Only two commutations are needed to make the explicit word succeed in an image. -/
theorem trial_of_commuting {G : Type*} [Group G] (φ : F →* G)
    (h1 : Commute (φ (Y⁻¹*X^6)) (φ X * φ (Y⁻¹*X^6) * (φ X)⁻¹))
    (h5 : Commute (φ ((Y^5)⁻¹*X^30)) (φ X * φ ((Y^5)⁻¹*X^30) * (φ X)⁻¹)) :
    φ (trialWord*r*trialWord⁻¹) = φ e := by
  have identity (h : F) (comm : Commute (φ h) (φ X * φ h * (φ X)⁻¹)) :
      φ (X^2*h*X⁻¹*h⁻¹) = φ (turn h * X * (turn h)⁻¹) := by
    simp only [turn,map_mul,map_inv,map_pow]
    calc
      _ = φ X * ((φ X * φ h * (φ X)⁻¹) * (φ h)⁻¹) := by simp only [pow_two,mul_assoc]
      _ = φ X * ((φ h)⁻¹ * (φ X * φ h * (φ X)⁻¹)) := by rw [comm.inv_left.eq]
      _ = _ := by group
  have hr : r = X^2*hFive*X⁻¹*hFive⁻¹ := by rw [r_form]; unfold hFive; group
  have he : e = X^2*hOne*X⁻¹*hOne⁻¹ := by rw [e_form]; unfold hOne; group
  have ht : trialWord = turn hOne * (turn hFive)⁻¹ := by unfold trialWord turn hOne hFive; group
  rw [ht,map_mul,map_mul,hr,identity hFive h5,he,identity hOne h1]
  simp only [map_mul,map_inv]
  group

theorem trial_in_metabelian_images {G : Type*} [Group G] [IsMulCommutative (commutator G)]
    (θ : Q →* G) : θ (CubicTarget.project (trialWord*r*trialWord⁻¹)) = θ (CubicTarget.project e) := by
  let φ := θ.comp CubicTarget.project
  let η := Abelianization.of.comp φ
  have hr : η r = η X := by
    rw [r_form]
    simp only [map_mul,map_pow,map_inv]
    calc
      _ = (η X)^2 * (η X)⁻¹ * ((η Y)^5)⁻¹ * (η Y)^5 := by ac_rfl
      _ = _ := by group
  have hf : η f = (η Y)⁻¹ := by
    rw [f_form]
    simp only [map_mul,map_pow,map_inv]
    calc
      _ = (η X)⁻¹ * η X * (η Y)^3 * ((η Y)^4)⁻¹ := by ac_rfl
      _ = _ := by group
  have ha : η dx = 1 := by rw [map_commutatorElement]; exact (Commute.all _ _).commutator_eq
  have hv : η v = 1 := by simp [v,CubicCover.correction,map_pow,ha]
  have rel : η middle = 1 := by
    change Abelianization.of (θ (CubicTarget.project middle)) = 1
    rw [quotient_readings.1,map_one,map_one]
  have hy : η Y = (η X)^6 := by
    change η ((f*r^(6 : ℤ))*v) = 1 at rel
    simpa only [map_mul,map_pow,map_zpow,hr,hf,hv,mul_one,inv_mul_eq_one,zpow_ofNat] using rel
  have local_comm (h : F) (zero : η h = 1) : Commute (φ h) (φ X * φ h * (φ X)⁻¹) := by
    have hh : φ h ∈ commutator G := by rw [← Abelianization.ker_of G]; exact zero
    have conj := Subgroup.Normal.conj_mem (H := commutator G) inferInstance _ hh (φ X)
    exact congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨φ h,hh⟩ : commutator G) ⟨_,conj⟩)
  apply trial_of_commuting φ
  · apply local_comm
    rw [map_mul,map_inv,map_pow,hy,inv_mul_cancel]
  · apply local_comm
    rw [map_mul,map_inv,map_pow,map_pow,hy]; group

def passesAffine14 (g : F) : Prop := rep (g*r*g⁻¹) = rep e

theorem necessary_affine14 {g : F} (h : CubicTarget.project (g*r*g⁻¹) = CubicTarget.project e) :
    passesAffine14 g := by simpa only [passesAffine14,fromQ_project] using congrArg fromQ h

set_option maxRecDepth 24000 in
private theorem read_trial : (rep trialWord).val = affine 0 4714935 := by decide +kernel

set_option maxRecDepth 24000 in
private theorem trial_matrix : affine 0 4714935 * affine 1 3122267 =
    affine 1 4443445 * affine 0 4714935 := by
  calc
    _ = affine 1 859934 := by decide +kernel
    _ = _ := (by decide +kernel : affine 1 4443445 * affine 0 4714935 = affine 1 859934).symm

set_option maxRecDepth 24000 in
theorem trial_readings : offset trialWord = 98 ∧ passesAffine14 trialWord := by
  constructor
  · decide +kernel
  · unfold passesAffine14
    rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change (rep trialWord).val * (rep r).val = (rep e).val * (rep trialWord).val
    rw [read_trial,read_r,read_e]
    exact trial_matrix

/-- A nonmetabelian quotient image retaining the same trial word. -/
private def ten : F →* Equiv.Perm (Fin 10) := FreeGroup.lift fun i =>
  if i = 0 then [0,1,2,4,6,9,5,7].formPerm * [3,8].formPerm
  else [0,1,2,3].formPerm * [4,5,6,7].formPerm

private def tenFromQ : Q →* Equiv.Perm (Fin 10) := QuotientGroup.lift _ ten
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · change ten middle = 1; decide +kernel
    · change ten ⁅cube,X⁆ = 1; decide +kernel
    · change ten ⁅cube,Y⁆ = 1; decide +kernel))

theorem noncommuting_in_Q :
    ¬ Commute (CubicTarget.project ⁅X,Y⁆) (CubicTarget.project (X*⁅X,Y⁆*X⁻¹)) := by
  intro h
  have bad : ¬ Commute (ten ⁅X,Y⁆) (ten (X*⁅X,Y⁆*X⁻¹)) := by
    unfold Commute SemiconjBy; decide +kernel
  exact bad (h.map tenFromQ)

theorem trial_at_ten : tenFromQ (CubicTarget.project (trialWord*r*trialWord⁻¹)) =
    tenFromQ (CubicTarget.project e) := by
  change ten (trialWord*r*trialWord⁻¹) = ten e
  decide +kernel

open Lean in
run_cmd do
  for n in [``excludes_subgroup,``excludes_commutator_powers,``excludes_lift_conjugator,
      ``trial_of_commuting,``trial_in_metabelian_images,``necessary_affine14,``trial_readings,``noncommuting_in_Q,``trial_at_ten] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicConjugators
