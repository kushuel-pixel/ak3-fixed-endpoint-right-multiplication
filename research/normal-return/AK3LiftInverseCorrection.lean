import AK3LiftPlacedCorrection

/-! A single eleven-point action reads the signed number of B's in a correction word. -/
namespace AK3.Lift.InverseCorrection

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks AK3.SSeven.Endpoint
open SingleCorrection (dx dy)
open PlacedCorrection (candidate errors)

set_option maxRecDepth 24000

def eleven : F →* Equiv.Perm (Fin 11) := FreeGroup.lift fun i =>
  if i = 0 then [0,1,6,3,10,2].formPerm * [4,7].formPerm * [5,9,8].formPerm
  else [1,2,3,4,5].formPerm * [6,7,8,9,10].formPerm

theorem readings :
    eleven dx = 1 ∧ eleven f = eleven dy ∧ (eleven dy)^4 = 1 ∧
    (eleven r)^6 = 1 ∧ (eleven e)^6 ≠ 1 := by decide +kernel

theorem point_reading :
    ((eleven dy)^2) 0 = 6 ∧ ((eleven r)^6) 0 = 0 ∧ ((eleven e)^6) 0 = 9 := by decide +kernel

/-- The letters of w denote A and B here. Its degrees ex and ey count their
signed occurrences before substitution into the ambient free group. -/
def substitute : F →* F := FreeGroup.lift fun i => if i = 0 then dx else dy

private theorem word_mem (w : F) : substitute w ∈ MiddleCorrections.corrections := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | of i =>
    fin_cases i
    · exact Subgroup.subset_normalClosure (Set.mem_insert ..)
    · exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  | inv_of i ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb

private theorem read_word {G : Type*} [Group G] (φ : F →* G) (v : G) (a b : ℤ)
    (ha : φ dx = v^a) (hb : φ dy = v^b) (w : F) :
    φ (substitute w) = v^(a * ex w + b * ey w) := by
  induction w using FreeGroup.induction_on with
  | one => change φ (substitute 1) = v^(a * 0 + b * 0); simp
  | of i =>
    fin_cases i
    · change φ dx = v^(a * 1 + b * 0)
      simpa only [mul_one,mul_zero,add_zero] using ha
    · change φ dy = v^(a * 0 + b * 1)
      simpa only [mul_one,mul_zero,zero_add] using hb
  | inv_of i ih =>
    rw [map_inv,map_inv,ih,ex_inv,ey_inv,← zpow_neg]
    congr 1
    ring
  | mul x y hx hy =>
    rw [map_mul,map_mul,hx,hy,ex_mul,ey_mul,← zpow_add]
    congr 1
    ring

/-- Exact scope of the identity test on words in A and B, for every integer k. -/
theorem identity_iff (k : ℤ) (w : F) :
    eleven (powerCandidate k * substitute w) = 1 ↔ k % 6 = 0 ∧ ey w % 4 = 3 := by
  obtain ⟨ax,_,bp,rp,_⟩ := readings
  have read : eleven (substitute w) = (eleven dy)^(ey w) := by
    simpa using read_word eleven (eleven dy) 0 1 (by simpa using ax) (by simp) w
  have table : ∀ i : Fin 6, ∀ j : Fin 4,
      eleven f * (eleven r)^i.val * (eleven dy)^j.val = 1 ↔ i.val = 0 ∧ j.val = 3 := by
    decide +kernel
  let i : Fin 6 := ⟨(k % 6).toNat,by omega⟩
  let j : Fin 4 := ⟨(ey w % 4).toNat,by omega⟩
  have hi : (i.val : ℤ) = k % 6 := by dsimp [i]; omega
  have hj : (j.val : ℤ) = ey w % 4 := by dsimp [j]; omega
  simp only [powerCandidate,map_mul,map_zpow,read]
  rw [zpow_eq_zpow_emod' k rp,zpow_eq_zpow_emod' (ey w) bp]
  change eleven f * (eleven r)^(k % 6) * (eleven dy)^(ey w % 4) = 1 ↔ _
  rw [← hi,← hj,zpow_natCast,zpow_natCast,table]
  omega

private theorem hidden {H : Subgroup F} [H.Normal] (a : dx ∈ H) (b : dy^4 ∈ H) :
    errors 1 4 ≤ H := by
  have ha : dx^(1 : ℕ) ∈ H := by rwa [pow_one]
  exact Subgroup.normalClosure_le_normal (Set.insert_subset ha (Set.singleton_subset_iff.mpr b))

private theorem hidden_killed {t : F} (ht : t ∈ errors 1 4) : eleven t = 1 := by
  apply hidden (H := eleven.ker) readings.1 _ ht
  exact MonoidHom.mem_ker.mpr (by rw [map_pow]; exact readings.2.2.1)

private theorem exclude {u : F} (left : Block r f u) (killed : eleven u = 1) : ¬ Block u r e := by
  intro right
  have conj := (right_iff_conj ((block_iff_matches ..).mp left)).mp ((block_iff_matches ..).mp right)
  have eq := (conj_in_image eleven killed conj).pow 6
  exact readings.2.2.2.2 (isConj_one_right.mp (readings.2.2.2.1 ▸ eq))

/-- Arbitrary order, length and inverses, as well as extra conjugates of A or B⁴
with arbitrary ambient conjugators. -/
theorem signed_B_obstruction {k : ℤ} (hk : k % 6 = 0) {w : F} (hb : ey w % 4 = 3)
    {t : F} (ht : t ∈ errors 1 4) :
    let u := powerCandidate k * substitute w * t
    Block r f u ∧ ¬ Block u r e := by
  dsimp only
  let C := MiddleCorrections.corrections
  have ha : dx ∈ C := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have hy : dy ∈ C := Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have left : Block r f (powerCandidate k * substitute w * t) := by
    rw [mul_assoc]
    exact MiddleCorrections.corrected_left k (C.mul_mem (word_mem w) (hidden ha (C.pow_mem hy 4) ht))
  refine ⟨left,exclude left ?_⟩
  rw [map_mul,(identity_iff k w).mpr ⟨hk,hb⟩,hidden_killed ht,one_mul]

theorem inverse_anywhere {k : ℤ} (hk : k % 6 = 0) (i l : ℤ) :
    let u := powerCandidate k * (dx^i * dy⁻¹ * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  dsimp only
  have left := PlacedCorrection.left_block k i (-1) l (errors 1 4).one_mem
  simp only [candidate,zpow_neg_one,mul_one] at left
  refine ⟨left,exclude left ?_⟩
  rw [powerCandidate,map_mul,map_mul,map_zpow,zpow_eq_zpow_emod' k readings.2.2.2.1]
  change eleven f * (eleven r)^(k % 6) * _ = 1
  simp only [hk,zpow_zero,mul_one,map_mul,map_zpow,map_inv,readings.1,one_zpow,one_mul,
    readings.2.1,mul_inv_cancel]

/-- At k = 6, putting zero or one signed B anywhere in the A-word always
produces a left endpoint whose right block is impossible. -/
theorem at_most_one_B (i l h : ℤ) (hlo : -1 ≤ h) (hhi : h ≤ 1) :
    Block r f (candidate 6 i h l) ∧ ¬ Block (candidate 6 i h l) r e := by
  have signs : h = -1 ∨ h = 0 ∨ h = 1 := by omega
  rcases signs with rfl | rfl | rfl
  · simpa only [candidate,zpow_neg_one] using inverse_anywhere (k := 6) (by decide) i l
  · simpa only [candidate,zpow_zero,mul_one,← zpow_add] using
      (SingleCorrection.all_powers (k := 6) (by decide) (i+l))
  · simpa only [candidate,zpow_one] using PlacedCorrection.single_B_anywhere i l

/-- The old nine-point obstruction and the eleven-point obstruction constrain
the signed counts of the same correction word. -/
theorem both_counts {k : ℤ} (hk : k % 18 = 6) (w : F)
    (path : Block (powerCandidate k * substitute w) r e) :
    ex w % 7 ≠ 0 ∧ ey w % 4 ≠ 3 := by
  constructor
  · intro h
    let H := Subgroup.normalClosure ({dy,dx^7} : Set F)
    let q := QuotientGroup.mk' H
    have ab : dy ∈ H := Subgroup.subset_normalClosure (Set.mem_insert ..)
    have aa : dx^7 ∈ H :=
      Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have qa : (q dx)^7 = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr aa
    have qb : q dy = 1 := (QuotientGroup.eq_one_iff _).mpr ab
    have read : q (substitute w) = (q dx)^(ex w) := by
      simpa using read_word q (q dx) 1 0 (by simp) (by simpa using qb) w
    have killed : q (substitute w) = 1 := by
      rw [read,zpow_eq_zpow_emod' (ex w) qa]
      change (q dx)^(ex w % 7) = 1
      rw [h,zpow_zero]
    exact MiddleCorrections.blocked_at_six (by omega) ((QuotientGroup.eq_one_iff _).mp killed) path
  · intro h
    have blocked := (signed_B_obstruction (k := k) (by omega) h (errors 1 4).one_mem).2
    exact blocked (by simpa only [mul_one] using path)

open Lean in
run_cmd do
  for n in [``readings, ``point_reading, ``identity_iff, ``signed_B_obstruction, ``inverse_anywhere, ``at_most_one_B,
      ``both_counts] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.InverseCorrection
