import AK3LiftSingleCorrection

/-! The same middle word on both sides, with [y,r] between powers of [x,r]. -/
namespace AK3.Lift.PlacedCorrection

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx dy)
open Power54 (M)

set_option maxRecDepth 24000

def candidate (k i h l : ℤ) : F := powerCandidate k * (dx^i * dy^h * dx^l)

/-- Conjugates of these powers and their inverses are invisible in the relevant
quotients by the center. -/
abbrev errors (m n : ℕ) := Subgroup.normalClosure ({dx^m, dy^n} : Set F)

private theorem errors_le {m n : ℕ} {H : Subgroup F} [H.Normal]
    (hx : dx^m ∈ H) (hy : dy^n ∈ H) : errors m n ≤ H :=
  Subgroup.normalClosure_le_normal (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))

theorem left_block (k i h l : ℤ) {m n : ℕ} {t : F} (ht : t ∈ errors m n) :
    Block r f (candidate k i h l * t) := by
  let C := MiddleCorrections.corrections
  have hx : dx ∈ C := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have hy : dy ∈ C := Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hidden : errors m n ≤ C := errors_le (C.pow_mem hx m) (C.pow_mem hy n)
  unfold candidate
  rw [mul_assoc]
  exact MiddleCorrections.corrected_left k (C.mul_mem
    (C.mul_mem (C.mul_mem (C.zpow_mem hx i) (C.zpow_mem hy h)) (C.zpow_mem hx l)) (hidden ht))

private structure Periods where
  rPeriod : ℕ
  bPeriod : ℕ
  before : ℕ
  after : ℕ
  aPeriod : ℕ

private def Periods.matches (s : Periods) (k i h l : ℤ) : Prop :=
  k % s.rPeriod = 6 % (s.rPeriod : ℤ) ∧ i % s.aPeriod = s.before ∧
  h % s.bPeriod = 1 % (s.bPeriod : ℤ) ∧ l % s.aPeriod = s.after

/-- The witness reads the word modulo the center and distinguishes r and e
upstairs. The last factor may be any word in the indicated normal closure. -/
private theorem excludes {G : Type*} [Group G] (φ : F →* G) (s : Periods)
    (rp : (φ r)^s.rPeriod ∈ Subgroup.center G) (ap : (φ dx)^s.aPeriod ∈ Subgroup.center G)
    (bp : (φ dy)^s.bPeriod ∈ Subgroup.center G)
    (base : φ (powerCandidate 6) * ((φ dx)^s.before * φ dy * (φ dx)^s.after) ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e)) {k i h l : ℤ} (hm : s.matches k i h l)
    {m n : ℕ} (hx : s.aPeriod ∣ m) (hn : s.bPeriod ∣ n) {t : F} (ht : t ∈ errors m n) :
    ¬ Block (candidate k i h l * t) r e := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let ψ := q.comp φ
  have period (w : F) (m : ℕ) (hw : (φ w)^m ∈ Subgroup.center G) : (ψ w)^m = 1 := by
    change (q (φ w))^m = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hw
  have reduce (w : F) (m : ℕ) (hw : (φ w)^m ∈ Subgroup.center G) (a b : ℤ)
      (hab : a % m = b % m) : (ψ w)^a = (ψ w)^b := by
    rw [zpow_eq_zpow_emod' a (period w m hw), zpow_eq_zpow_emod' b (period w m hw), hab]
  have ker : errors m n ≤ ψ.ker := by
    apply errors_le
    · obtain ⟨v,rfl⟩ := hx
      exact MonoidHom.mem_ker.mpr (by rw [map_pow, pow_mul, period dx _ ap, one_pow])
    · obtain ⟨v,rfl⟩ := hn
      exact MonoidHom.mem_ker.mpr (by rw [map_pow, pow_mul, period dy _ bp, one_pow])
  obtain ⟨hk,hi,hh,hl⟩ := hm
  have mid : φ (candidate k i h l * t) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ (candidate k i h l * t) = 1
    have anchor : ψ (candidate 6 s.before 1 s.after) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      simpa only [candidate,map_mul,map_zpow,map_pow,zpow_one,zpow_natCast] using base
    simp only [candidate,powerCandidate,map_mul,map_zpow,show ψ t = 1 from ker ht,mul_one] at anchor ⊢
    rw [reduce r _ rp _ _ hk, reduce dy _ bp _ _ hh]
    have before : (ψ dx)^i = (ψ dx)^(s.before : ℤ) := by
      rw [zpow_eq_zpow_emod' i (period dx _ ap)]
      exact congrArg (fun z : ℤ => (ψ dx)^z) hi
    have after : (ψ dx)^l = (ψ dx)^(s.after : ℤ) := by
      rw [zpow_eq_zpow_emod' l (period dx _ ap)]
      exact congrArg (fun z : ℤ => (ψ dx)^z) hl
    rw [before,after]
    exact anchor
  intro path
  exact apart (central_image_test ((block_iff_matches ..).mp (left_block k i h l ht))
    ((block_iff_matches ..).mp path) φ (fun w => (Subgroup.mem_center_iff.mp mid (φ w)).symm))

private structure MatrixTest extends Periods where
  p : ℕ
  x : (M p)ˣ
  y : (M p)ˣ

private def MatrixTest.action (s : MatrixTest) : F →* (M s.p)ˣ :=
  FreeGroup.lift fun i => if i = 0 then s.x else s.y

private abbrev Scalar {p : ℕ} (g : (M p)ˣ) :=
  (g : M p) = Matrix.scalar (Fin 2) ((g : M p) 0 0)

private def MatrixTest.Valid (s : MatrixTest) : Prop :=
  let φ := s.action
  Scalar ((φ r)^s.rPeriod) ∧ Scalar ((φ dx)^s.aPeriod) ∧ Scalar ((φ dy)^s.bPeriod) ∧
    Scalar (φ (powerCandidate 6) * ((φ dx)^s.before * φ dy * (φ dx)^s.after)) ∧ (φ r : M s.p).trace ≠ (φ e : M s.p).trace

private instance (s : MatrixTest) : Decidable s.Valid := by unfold MatrixTest.Valid; infer_instance

private def matrix : Fin 12 → MatrixTest := ![
  ⟨⟨6, 7, 0, 0, 3⟩, 13,
    ⟨!![0,12;1,3], !![3,1;12,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![5,5;5,0], !![0,8;8,5], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨9, 2, 1, 0, 3⟩, 19,
    ⟨!![0,18;1,2], !![2,1;18,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![6,8;7,0], !![0,11;12,6], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨9, 9, 0, 1, 3⟩, 19,
    ⟨!![0,18;1,2], !![2,1;18,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,9;2,8], !![8,10;17,0], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨6, 14, 1, 1, 3⟩, 29,
    ⟨!![0,27;1,12], !![6,1;14,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![6,5;0,5], !![5,24;0,6], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨24, 6, 1, 2, 3⟩, 23,
    ⟨!![0,18;1,6], !![15,1;9,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![2,18;14,0], !![0,5;9,2], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨8, 4, 2, 2, 3⟩, 17,
    ⟨!![0,16;1,3], !![3,1;16,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![3,4;0,6], !![6,13;0,3], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨6, 7, 0, 2, 6⟩, 13,
    ⟨!![0,12;1,3], !![3,1;12,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![11,1;2,5], !![5,12;11,11], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨60, 30, 0, 1, 2⟩, 61,
    ⟨!![0,59;1,2], !![1,1;30,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![25,51;1,46], !![46,10;60,25], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨30, 31, 3, 2, 6⟩, 61,
    ⟨!![0,60;1,24], !![24,1;60,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![57,48;0,15], !![15,13;0,57], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨4, 11, 2, 4, 6⟩, 23,
    ⟨!![0,22;1,11], !![11,1;22,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![4,22;0,6], !![6,1;0,4], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨2, 3, 5, 4, 6⟩, 11,
    ⟨!![0,9;1,1], !![6,1;5,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![1,5;0,1], !![1,6;0,1], by decide +kernel, by decide +kernel⟩⟩,
  ⟨⟨192, 97, 3, 5, 6⟩, 193,
    ⟨!![0,188;1,96], !![135,1;77,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![91,75;3,187], !![187,118;190,91], by decide +kernel, by decide +kernel⟩⟩]

set_option maxHeartbeats 8000000 in
private theorem matrix_valid (a : Fin 12) : (matrix a).Valid := by
  fin_cases a <;> decide +kernel

/-- Numerical reading in the last residue pair, at its representative (3,5). -/
theorem last_reading :
    let φ := (matrix 11).action
    let u := candidate 6 3 1 5
    (φ u).val = Matrix.scalar (Fin 2) 125 ∧ (φ r).val.trace = 16 ∧
      (φ e).val.trace = 62 := by
  dsimp only
  simp only [candidate,map_mul,map_zpow,zpow_one]
  decide +kernel

private def Excludes (s : Periods) : Prop :=
  ∀ {k i h l : ℤ}, s.matches k i h l → ∀ {m n : ℕ}, s.aPeriod ∣ m → s.bPeriod ∣ n →
    ∀ {t : F}, t ∈ errors m n → ¬ Block (candidate k i h l * t) r e

private theorem matrix_excludes (a : Fin 12) : Excludes (matrix a).toPeriods := by
  obtain ⟨rp,ap,bp,base,apart⟩ := matrix_valid a
  exact excludes (matrix a).action (matrix a).toPeriods
    (Power54.central_of_scalar rp) (Power54.central_of_scalar ap)
    (Power54.central_of_scalar bp) (Power54.central_of_scalar base)
    (fun h => apart (Power48.trace_of_conjugate h))

private def nineA : F →* Equiv.Perm (Fin 9) := FreeGroup.lift fun i =>
  if i = 0 then [0,1,4,3,8,7].formPerm * [2,6].formPerm
  else [1,2,3].formPerm * [4,5,6,7,8].formPerm

private def nineB : F →* Equiv.Perm (Fin 9) := FreeGroup.lift fun i =>
  if i = 0 then [0,2,7].formPerm * [1,4,8].formPerm * [5,6].formPerm
  else [2,3,4,5,6,7,8].formPerm

private def permValid (φ : F →* Equiv.Perm (Fin 9)) (s : Periods) : Prop :=
  (φ r)^s.rPeriod = 1 ∧ (φ dx)^s.aPeriod = 1 ∧ (φ dy)^s.bPeriod = 1 ∧
    φ (powerCandidate 6) * ((φ dx)^s.before * φ dy * (φ dx)^s.after) = 1 ∧ (φ e)^s.rPeriod ≠ 1

private instance (φ : F →* Equiv.Perm (Fin 9)) (s : Periods) : Decidable (permValid φ s) := by
  unfold permValid
  infer_instance

private theorem perm_excludes (φ : F →* Equiv.Perm (Fin 9)) (s : Periods)
    (cert : permValid φ s) : Excludes s := by
  intro k i h l hm m n ha hb t ht
  obtain ⟨rp,ap,bp,base,apart⟩ := cert
  have central {g : Equiv.Perm (Fin 9)} (h : g = 1) : g ∈ Subgroup.center _ :=
    h ▸ (Subgroup.center _).one_mem
  exact excludes φ s (central rp) (central ap) (central bp) (central base)
    (fun conj => apart (isConj_one_right.mp (rp ▸ conj.pow s.rPeriod))) hm ha hb ht

private theorem nineA_excludes : Excludes ⟨6,6,2,0,3⟩ :=
  perm_excludes nineA _ (by decide +kernel)

private theorem nineB_excludes : Excludes ⟨10,7,5,1,6⟩ :=
  perm_excludes nineB _ (by decide +kernel)

/-- Every exponent before B is allowed in this wider range of k and h. -/
theorem trailing_with_errors {k h l : ℤ} (hk : k % 18 = 6) (hh : h % 42 = 1)
    (hl : l % 3 = 0) (i : ℤ) {t : F} (ht : t ∈ errors 3 42) :
    Block r f (candidate k i h l * t) ∧ ¬ Block (candidate k i h l * t) r e := by
  refine ⟨left_block k i h l ht,?_⟩
  have cases : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases cases with hi | hi | hi
  · apply matrix_excludes 0 _ (by decide) (by decide) ht
    change k % 6 = 0 ∧ i % 3 = 0 ∧ h % 7 = 1 ∧ l % 3 = 0
    omega
  · apply matrix_excludes 1 _ (by decide) (by decide) ht
    change k % 9 = 6 ∧ i % 3 = 1 ∧ h % 2 = 1 ∧ l % 3 = 0
    omega
  · apply nineA_excludes _ (by decide) (by decide) ht
    change k % 6 = 0 ∧ i % 3 = 2 ∧ h % 6 = 1 ∧ l % 3 = 0
    omega

private def tests (j : Fin 14) : Periods :=
  if hj : j.val < 12 then (matrix ⟨j.val,hj⟩).toPeriods
  else if j.val = 12 then ⟨6,6,2,0,3⟩ else ⟨10,7,5,1,6⟩

private theorem checked (j : Fin 14) : Excludes (tests j) := by
  unfold tests
  split
  · exact matrix_excludes _
  · split
    · exact nineA_excludes
    · exact nineB_excludes

/-- Each residue pair chooses one witness. Its periods divide the three common
periods, so exactly the same witness applies to every lift of the pair to ℤ. -/
private theorem cover (a b : Fin 6) : ∃ j : Fin 14,
    let s := tests j
    (s.rPeriod : ℤ) ∣ 2880 ∧ s.aPeriod ∣ 6 ∧ s.bPeriod ∣ 41677020 ∧
    a.val % s.aPeriod = s.before ∧ b.val % s.aPeriod = s.after := by
  revert a b
  decide +kernel

theorem all_placements_with_errors {k h : ℤ} (hk : k % 2880 = 6) (hh : h % 41677020 = 1)
    (i l : ℤ) {t : F} (ht : t ∈ errors 6 41677020) :
    Block r f (candidate k i h l * t) ∧ ¬ Block (candidate k i h l * t) r e := by
  refine ⟨left_block k i h l ht,?_⟩
  let a : Fin 6 := ⟨(i%6).toNat,by omega⟩
  let b : Fin 6 := ⟨(l%6).toNat,by omega⟩
  obtain ⟨j,hr,ha,hb,hi,hl⟩ := cover a b
  apply checked j _ ha hb ht
  have ap : ((tests j).aPeriod : ℤ) ∣ 6 := by exact_mod_cast ha
  have bp : ((tests j).bPeriod : ℤ) ∣ 41677020 := by exact_mod_cast hb
  have liftResidue (v : ℤ) (z : Fin 6) (hz : (z.val : ℤ) = v % 6) (c : ℕ)
      (h : z.val % (tests j).aPeriod = c) : v % (tests j).aPeriod = c := by
    have cast : (z.val : ℤ) % (tests j).aPeriod = c := by exact_mod_cast h
    rwa [hz,Int.emod_emod_of_dvd v ap] at cast
  refine ⟨?_,liftResidue i a (by dsimp [a]; omega) _ hi,?_,
    liftResidue l b (by dsimp [b]; omega) _ hl⟩
  · rw [← Int.emod_emod_of_dvd k hr,hk]
  · rw [← Int.emod_emod_of_dvd h bp,hh]

/-- A single B anywhere between powers of A cannot connect the blocks at k = 6. -/
theorem single_B_anywhere (i l : ℤ) :
    let u := powerCandidate 6 * (dx^i * dy * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  simpa only [candidate,zpow_one,mul_one] using
    all_placements_with_errors (k := 6) (h := 1) (by decide) (by decide) i l (errors 6 41677020).one_mem

open Lean in
run_cmd do
  for n in [``left_block, ``last_reading, ``trailing_with_errors, ``all_placements_with_errors,
      ``single_B_anywhere] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.PlacedCorrection
