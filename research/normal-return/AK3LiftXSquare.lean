import AK3LiftAnchorWords

/-! The conjugator x² at every interior and exterior exponent. -/
namespace AK3.Lift.XSquare

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx)

def correction (i j l : ℤ) : F := dx^i * (X^2 * dx^j * (X^2)⁻¹) * dx^l

private abbrev quotient (n : ℕ) := rowProjection (dx^n)

/-- Equality in the quotient imposing Aⁿ = 1 transfers to every action with that relation. -/
private theorem read_eq {G : Type*} [Group G] (φ : F →* G) {n : ℕ} (period : (φ dx)^n = 1)
    {c v : F} (same : quotient n c = quotient n v) : φ c = φ v := by
  have sub : rowNormal (dx^n) ≤ φ.ker := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (by change φ (dx^n) = 1; rwa [map_pow]))
  exact congrArg (QuotientGroup.lift _ φ sub) same

private theorem period_of_dvd {G : Type*} [Group G] {a : G} {n m : ℕ}
    (period : a^n = 1) (divides : n ∣ m) : a^m = 1 := by
  obtain ⟨t,rfl⟩ := divides
  rw [pow_mul,period,one_pow]

private theorem first_block {n : ℕ} {c : F} {i j l : ℤ}
    (same : quotient n c = quotient n (correction i j l)) :
    Block r f (powerCandidate 6 * c) := by
  let π := rowProjection dx
  have killed : π dx = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have value := read_eq π (by rw [killed,one_pow]) same
  have hc : c ∈ rowNormal dx := (QuotientGroup.eq_one_iff _).mp (by
    change π c = 1
    simpa [correction,map_mul,map_zpow,killed] using value)
  exact (AnchorWords.arbitrary_correction 6 hc).1

private theorem divisible_block {n m : ℕ} (hp : m ∈ [2,3,5,7,11,13,17]) (hm : m ∣ n)
    {i j l : ℤ} {c : F} (same : quotient n c = quotient n (correction i j l))
    (hj : j % (m : ℤ) = 0) : ¬ Block (powerCandidate 6 * c) r e := by
  let π := quotient m
  have period : (π dx)^m = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have value := read_eq π (period_of_dvd period hm) same
  intro right
  apply AnchorWords.avoids_tested_cyclic right m hp (i+l)
  apply (QuotientGroup.eq_one_iff _).mp
  change π (c / dx^(i+l)) = 1
  rw [map_div,div_eq_one,value]
  simp only [correction,map_mul,map_inv,map_zpow,zpow_eq_zpow_emod' j period,hj,zpow_zero,
    mul_one,mul_inv_cancel,zpow_add]

private structure Row where
  modulus : ℕ
  before : ℕ
  inner : ℕ
  after : ℕ

private def Row.anchor {G : Type*} [Group G] (s : Row) (φ : F →* G) : G :=
  φ (powerCandidate 6) * ((φ dx)^s.before *
    ((φ X)^2 * (φ dx)^s.inner * ((φ X)^2)⁻¹) * (φ dx)^s.after)

private theorem exclude_row {G : Type*} [Group G] (s : Row) (φ : F →* G)
    (per : (φ dx)^s.modulus ∈ Subgroup.center G) (base : s.anchor φ ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e)) {n : ℕ} (hm : s.modulus ∣ n)
    {i j l : ℤ} {c : F} (same : quotient n c = quotient n (correction i j l))
    (hi : i % s.modulus = s.before) (hj : j % s.modulus = s.inner)
    (hl : l % s.modulus = s.after) : ¬ Block (powerCandidate 6 * c) r e := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let ψ := q.comp φ
  have period : (ψ dx)^s.modulus = 1 := by
    change (q (φ dx))^s.modulus = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr per
  have reduce (z : ℤ) (v : ℕ) (h : z % s.modulus = v) : (ψ dx)^z = (ψ dx)^v := by
    rw [zpow_eq_zpow_emod' z period,h,zpow_natCast]
  have ref : q (s.anchor φ) = 1 := (QuotientGroup.eq_one_iff _).mpr base
  have central : φ (powerCandidate 6 * c) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ (powerCandidate 6 * c) = 1
    rw [map_mul,read_eq ψ (period_of_dvd period hm) same]
    simp only [correction,map_mul,map_zpow,map_pow,map_inv]
    rw [reduce i _ hi,reduce j _ hj,reduce l _ hl]
    simp only [Row.anchor,map_mul,map_pow,map_inv] at ref
    exact ref
  intro right
  exact apart (central_image_test ((block_iff_matches ..).mp (first_block same))
    ((block_iff_matches ..).mp right) φ (fun v => (Subgroup.mem_center_iff.mp central (φ v)).symm))

private def action {G : Type*} [Group G] (x y : G) : F →* G :=
  FreeGroup.lift fun i => if i = 0 then x else y

private def unit {p : ℕ} (a b : Power54.M p) (hab : a*b = 1 := by decide +kernel)
    (hba : b*a = 1 := by decide +kernel) : (Power54.M p)ˣ := ⟨a,b,hab,hba⟩

private inductive Probe where
  | matrices (p : ℕ) (x y : (Power54.M p)ˣ)
  | permutations (n order : ℕ) (x y : Equiv.Perm (Fin n))

private abbrev Scalar {p : ℕ} (a : (Power54.M p)ˣ) :=
  a.val = Matrix.scalar (Fin 2) (a.val 0 0)

private def Probe.Valid (s : Row) : Probe → Prop
  | .matrices _ x y =>
    let φ := action x y
    Scalar ((φ dx)^s.modulus) ∧ Scalar (s.anchor φ) ∧ (φ r).val.trace ≠ (φ e).val.trace
  | .permutations _ k x y =>
    let φ := action x y
    (φ dx)^s.modulus = 1 ∧ s.anchor φ = 1 ∧ (φ r)^k = 1 ∧ (φ e)^k ≠ 1

private instance (s : Row) (t : Probe) : Decidable (t.Valid s) := by
  cases t <;> unfold Probe.Valid <;> infer_instance

private theorem Probe.excludes {s : Row} (t : Probe) (valid : t.Valid s) {n : ℕ}
    (hm : s.modulus ∣ n) {i j l : ℤ} {c : F} (same : quotient n c = quotient n (correction i j l))
    (hi : i % s.modulus = s.before) (hj : j % s.modulus = s.inner) (hl : l % s.modulus = s.after) :
    ¬ Block (powerCandidate 6 * c) r e := by
  cases t with
  | matrices p x y =>
    obtain ⟨period,base,apart⟩ := valid
    exact exclude_row s (action x y) (Power54.central_of_scalar period) (Power54.central_of_scalar base)
      (fun h => apart (Power48.trace_of_conjugate h)) hm same hi hj hl
  | permutations n k x y =>
    obtain ⟨period,base,rp,ep⟩ := valid
    exact exclude_row s (action x y) (period ▸ (Subgroup.center _).one_mem)
      (base ▸ (Subgroup.center _).one_mem) (fun h => ep (isConj_one_right.mp (rp ▸ h.pow k)))
      hm same hi hj hl

private def tests : Fin 21 → Row × Probe := ![
  ⟨⟨3,0,1,0⟩, .matrices 67 (unit !![0,65;1,2] !![1,1;33,0])
      (unit !![23,52;2,57] !![57,15;65,23])⟩,
  ⟨⟨3,0,1,1⟩, .matrices 41 (unit !![0,38;1,5] !![29,1;27,0])
      (unit !![13,18;1,33] !![33,23;40,13])⟩,
  ⟨⟨3,0,1,2⟩, .matrices 43 (unit !![0,41;1,9] !![26,1;21,0])
      (unit !![12,1;6,40] !![40,42;37,12])⟩,
  ⟨⟨3,0,2,0⟩, .matrices 7 (unit !![0,6;1,2] !![2,1;6,0])
      (unit !![3,3;1,6] !![6,4;6,3])⟩,
  ⟨⟨3,0,2,1⟩, .permutations 7 10 ([2,3,6,5].formPerm) ([0,1,2,3,4,5,6].formPerm)⟩,
  ⟨⟨3,0,2,2⟩, .matrices 7 (unit !![0,4;1,1] !![5,1;2,0])
      (unit !![2,3;2,0] !![0,4;5,2])⟩,
  ⟨⟨3,1,1,0⟩, .matrices 11 (unit !![0,10;1,5] !![5,1;10,0])
      (unit !![0,10;1,2] !![2,1;10,0])⟩,
  ⟨⟨3,1,1,1⟩, .matrices 293 (unit !![0,292;1,96] !![96,1;292,0])
      (unit !![288,208;1,134] !![134,85;292,288])⟩,
  ⟨⟨3,1,1,2⟩, .matrices 41 (unit !![0,38;1,12] !![4,1;27,0])
      (unit !![3,1;5,2] !![2,40;36,3])⟩,
  ⟨⟨3,1,2,0⟩, .matrices 19 (unit !![0,18;1,4] !![4,1;18,0])
      (unit !![11,4;1,16] !![16,15;18,11])⟩,
  ⟨⟨3,1,2,1⟩, .matrices 67 (unit !![0,65;1,2] !![1,1;33,0])
      (unit !![23,52;2,57] !![57,15;65,23])⟩,
  ⟨⟨3,1,2,2⟩, .matrices 83 (unit !![0,82;1,41] !![41,1;82,0])
      (unit !![59,22;4,62] !![62,61;79,59])⟩,
  ⟨⟨3,2,1,0⟩, .matrices 7 (unit !![0,4;1,1] !![5,1;2,0])
      (unit !![0,6;1,2] !![2,1;6,0])⟩,
  ⟨⟨3,2,1,1⟩, .matrices 19 (unit !![0,18;1,4] !![4,1;18,0])
      (unit !![11,4;1,16] !![16,15;18,11])⟩,
  ⟨⟨3,2,2,0⟩, .matrices 47 (unit !![0,42;1,14] !![31,1;28,0])
      (unit !![20,19;1,1] !![1,28;46,20])⟩,
  ⟨⟨3,2,2,1⟩, .matrices 89 (unit !![0,86;1,20] !![66,1;59,0])
      (unit !![13,30;4,23] !![23,59;85,13])⟩,
  ⟨⟨3,2,2,2⟩, .matrices 431 (unit !![0,424;1,193] !![397,1;123,0])
      (unit !![228,425;2,206] !![206,6;429,228])⟩,
  ⟨⟨2,0,1,0⟩, .matrices 53 (unit !![0,51;1,1] !![27,1;26,0])
      (unit !![6,14;3,16] !![16,39;50,6])⟩,
  ⟨⟨6,2,1,5⟩, .matrices 37 (unit !![0,35;1,9] !![23,1;18,0])
      (unit !![14,26;1,31] !![31,11;36,14])⟩,
  ⟨⟨6,5,1,2⟩, .matrices 23 (unit !![0,22;1,11] !![11,1;22,0])
      (unit !![0,22;1,4] !![4,1;22,0])⟩,
  ⟨⟨6,5,1,5⟩, .matrices 73 (unit !![0,68;1,20] !![4,1;29,0])
      (unit !![27,7;1,3] !![3,66;72,27])⟩]

set_option maxHeartbeats 8000000 in
private theorem valid (v : Fin 21) : (tests v).2.Valid (tests v).1 := by
  fin_cases v <;> decide +kernel

private def Row.covers (s : Row) (n : ℕ) (a b c : ℤ) : Prop :=
  s.modulus ∣ n ∧ a % s.modulus = s.before ∧ b % s.modulus = s.inner ∧ c % s.modulus = s.after

private instance (s : Row) (n : ℕ) (a b c : ℤ) : Decidable (s.covers n a b c) := by
  unfold Row.covers
  infer_instance

private theorem cover_six : ∀ a b c : Fin 6, (b.val = 1 ∨ b.val = 5) →
    ∃ v, (tests v).1.covers 6 a.val b.val c.val := by decide +kernel

private theorem cover_three : ∀ a b c : Fin 3, b.val ≠ 0 →
    (a.val ≠ 2 ∨ b.val ≠ 1 ∨ c.val ≠ 2) →
    ∃ v, (tests v).1.covers 3 a.val b.val c.val := by decide +kernel

private def residue {n : ℕ} (hn : 0 < (n : ℤ)) (z : ℤ) : Fin n :=
  ⟨(z % n).toNat,by have := Int.emod_lt_of_pos z hn; omega⟩

private theorem residue_val {n : ℕ} (hn : 0 < (n : ℤ)) (z : ℤ) : ((residue hn z).val : ℤ) = z % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hn))

private theorem from_cover {n : ℕ} (hn : 0 < (n : ℤ)) {i j l : ℤ} {c : F}
    (same : quotient n c = quotient n (correction i j l))
    (hit : ∃ v, (tests v).1.covers n (residue hn i).val (residue hn j).val (residue hn l).val) :
    ¬ Block (powerCandidate 6 * c) r e := by
  obtain ⟨v,divides,hi,hj,hl⟩ := hit
  have div : ((tests v).1.modulus : ℤ) ∣ n := by exact_mod_cast divides
  simp only [residue_val,Int.emod_emod_of_dvd _ div] at hi hj hl
  exact (tests v).2.excludes (valid v) divides same hi hj hl

/-- The entire class of each correction modulo the normal closure of A⁶ is
reachable in the first block and obstructed in the second. -/
theorem of_same_image (i j l : ℤ) {c : F}
    (same : rowProjection (dx^(6 : ℕ)) c = rowProjection (dx^(6 : ℕ)) (correction i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  refine ⟨first_block same,?_⟩
  by_cases even : j % 2 = 0
  · exact divisible_block (m := 2) (by decide) (by decide) same even
  by_cases three : j % 3 = 0
  · exact divisible_block (m := 3) (by decide) (by decide) same three
  have pos : 0 < ((6 : ℕ) : ℤ) := by decide
  have hj := residue_val pos j
  exact from_cover pos same (cover_six (residue pos i) (residue pos j) (residue pos l) (by omega))

/-- The larger normal closure of A³ is allowed throughout 26 of the 27
triples of residues. -/
theorem of_same_image_mod_three (i j l : ℤ) {c : F}
    (covered : i % 3 ≠ 2 ∨ j % 3 ≠ 1 ∨ l % 3 ≠ 2)
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  refine ⟨first_block same,?_⟩
  by_cases three : j % 3 = 0
  · exact divisible_block (m := 3) (by decide) (by decide) same three
  have pos : 0 < ((3 : ℕ) : ℤ) := by decide
  have hi := residue_val pos i
  have hj := residue_val pos j
  have hl := residue_val pos l
  exact from_cover pos same
    (cover_three (residue pos i) (residue pos j) (residue pos l) (by omega) (by omega))

/-- No exterior exponents or interior exponent work for the conjugator x². -/
theorem all_exponents (i j l : ℤ) :
    Block r f (powerCandidate 6 * correction i j l) ∧ ¬ Block (powerCandidate 6 * correction i j l) r e :=
  of_same_image i j l rfl

/-- Modulo A⁶, a power of A on either side of the conjugator x² only changes
the exterior exponents. Arbitrary lifts of such conjugators are excluded. -/
theorem conjugator_class {g : F} (a b : ℤ)
    (hg : rowProjection (dx^(6 : ℕ)) g = rowProjection (dx^(6 : ℕ)) (dx^a * X^2 * dx^b))
    (i j l : ℤ) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  apply of_same_image (i+a) j (l-a)
  simp only [correction,map_mul,map_inv,map_pow,map_zpow,hg,zpow_add,zpow_sub]
  group

open Lean in
run_cmd do
  for n in [``of_same_image, ``of_same_image_mod_three, ``all_exponents, ``conjugator_class] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.XSquare
