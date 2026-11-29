import AK3LiftRecolor

/-! What it takes to join two row blocks using one intermediate word. -/
namespace AK3.Lift.SameMiddle

open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord AK3.SSeven.Endpoint

private theorem exponent_zpow (i : Fin 2) (w : F) (k : ℤ) :
    Class31Height.exponent i (w ^ k) = k * Class31Height.exponent i w := by
  simp [Class31Height.exponent]

/-- The power word and the primitive word have the same two signed exponent sums. -/
theorem same_exponents (k : ℤ) :
    (ex (powerCandidate k), ey (powerCandidate k)) = (k, -1) ∧
    (ex (cyclicCandidate k), ey (cyclicCandidate k)) = (k, -1) := by
  have xx : ex X = 1 := by decide +kernel
  have xy : ey X = 0 := by decide +kernel
  have yx : ex Y = 0 := by decide +kernel
  have yy : ey Y = 1 := by decide +kernel
  simp only [powerCandidate, cyclicCandidate, ex_mul, ey_mul, ex_inv, ey_inv,
    ex_f, ey_f, ex, ey, exponent_zpow, ex_r, ey_r, xx, xy, yx, yy]
  simp

/-- Both directions hold separately with the same exponent. For either of
these particular words to be used twice, one of its blocks is impossible. -/
theorem opposite_blocks {k : ℤ} (hk : |k| < 367567200) :
    (Block r f (powerCandidate k) ∧ ¬ Block (powerCandidate k) r e) ∧
    (¬ Block r f (cyclicCandidate k) ∧ Block (cyclicCandidate k) r e) := by
  exact ⟨⟨(block_iff_matches ..).mpr (power_left k),
      Recolor.interval_excluded (abs_lt.mp hk).1 (abs_lt.mp hk).2⟩,
    ⟨fun h => cyclic_not_left k ((block_iff_matches ..).mp h),
      (block_iff_matches ..).mpr (cyclic_right k)⟩⟩

/-- Equal values in the full quotient killing r allow the left block to
end at v, so the actual intermediate row of the joined route is v. -/
theorem join_at_right_word {u v : F} (left : Matches r f u)
    (same : rowProjection r u = rowProjection r v) (right : Matches v r e) :
    ThreeBlocks := by
  obtain ⟨neg,conj⟩ := left
  exact ExitRow.three_blocks_iff_two_matches.mpr ⟨v,⟨neg,same ▸ conj⟩,right⟩

/-- If v is killed on killing u, any block that works with v also works with u. -/
theorem transfer_block {u v a b : F} (inside : v ∈ rowNormal u) (right : Block v a b) :
    Block u a b := by
  exact (block_iff_matches ..).mpr (matches_in_image (rowProjection u)
    ((QuotientGroup.eq_one_iff _).mpr inside) ((block_iff_matches ..).mp right))

/-- Killing x^k y⁻¹ sets y = x^k, so the remaining value of a word is read
from the two exponent sums alone. -/
theorem cyclic_projection (k : ℤ) (w : F) :
    rowProjection (cyclicCandidate k) w =
      (rowProjection (cyclicCandidate k) X) ^ (ex w + k * ey w) := by
  let π := rowProjection (cyclicCandidate k)
  have killed : π (cyclicCandidate k) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  change π (X^k * Y⁻¹) = 1 at killed
  rw [map_mul, map_zpow, map_inv, mul_inv_eq_one] at killed
  change π w = (π X) ^ (ex w + k * ey w)
  induction w using FreeGroup.induction_on with
  | one => change π 1 = (π X) ^ ((0 : ℤ) + k * 0); simp
  | of i =>
    fin_cases i
    · change π X = (π X) ^ ((1 : ℤ) + k * 0)
      simp
    · change π Y = (π X) ^ ((0 : ℤ) + k * 1)
      simpa using killed.symm
  | inv_of i ih =>
    rw [map_inv, ih, ex_inv, ey_inv, ← zpow_neg]
    congr 1
    ring
  | mul a b ha hb =>
    rw [map_mul, ha, hb, ex_mul, ey_mul, ← zpow_add]
    congr 1
    ring

/-- The two fixed words impose strictly different relations throughout the
verified interval, even though their exponent sums are identical. -/
theorem strict_normal_closures {k : ℤ} (hk : |k| < 367567200) :
    rowNormal (powerCandidate k) < rowNormal (cyclicCandidate k) := by
  have hx := congrArg Prod.fst (same_exponents k).1
  have hy := congrArg Prod.snd (same_exponents k).1
  change ex (powerCandidate k) = k at hx
  change ey (powerCandidate k) = -1 at hy
  have inside : powerCandidate k ∈ rowNormal (cyclicCandidate k) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change rowProjection (cyclicCandidate k) (powerCandidate k) = 1
    rw [cyclic_projection, hx, hy]
    simp
  refine lt_of_le_not_ge (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr inside)) ?_
  intro reverse
  have contains := reverse (Subgroup.subset_normalClosure (Set.mem_singleton (cyclicCandidate k)))
  exact (opposite_blocks hk).1.2 (transfer_block contains (opposite_blocks hk).2.2)

/-- In the nine-point right action of the off-power branch (Fiber.lean at
ed6c319), x and y are these cycles. The opposite group reads letters left to right. -/
def nine : F →* (Equiv.Perm (Fin 9))ᵐᵒᵖ :=
  FreeGroup.lift (fun i => MulOpposite.op (if i = 0
    then [0,7,4,5,8,3,1,6,2].formPerm else [0,8,5,6,3,2,4].formPerm))

/-- The 10-point, period-six probe from AK3LiftMiddleWord. -/
private def ten : F →* Equiv.Perm (Fin 10) :=
  FreeGroup.lift (fun i => if i = 0 then [0,2,7,1,3,8,9,6,4,5].formPerm
    else [0,1].formPerm * [2,3,4,5,6,7,8,9].formPerm)

/-- The commutator has zero exponent sums and becomes trivial on killing r. -/
def corrected := powerCandidate 2 * (X * r^6 * X⁻¹ * (r^6)⁻¹)

theorem corrected_left_value :
    rowProjection r corrected = rowProjection r (powerCandidate 2) := by
  have hr : rowProjection r r = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  simp only [corrected, map_mul, map_pow, map_inv, hr]
  simp

theorem corrected_left : Matches r f corrected := by
  obtain ⟨neg, h⟩ := power_left 2
  exact ⟨neg, corrected_left_value.symm ▸ h⟩

theorem corrected_exponents : (ex corrected, ey corrected) = (2,-1) := by decide +kernel

/-- Both words pass the same exact left condition. This particular action
kills the power word and moves point 0 for the corrected one. -/
theorem nine_readings :
    nine (powerCandidate 2) = 1 ∧ MulOpposite.unop (nine corrected) 0 = 1 ∧
    (nine r)^2 ≠ 1 ∧ (nine e)^2 = 1 := by decide +kernel

/-- The ten-point probe kills the corrected word and separates the endpoints,
even though the nine-point probe does not kill that word. -/
theorem corrected_right_excluded : ¬ Block corrected r e := by
  have checks : ten (powerCandidate 2) = 1 ∧ (ten r)^6 = 1 ∧ (ten e)^6 ≠ 1 := by
    decide +kernel
  have killed : ten corrected = 1 := by
    simp only [corrected, map_mul, map_pow, map_inv, checks.1, checks.2.1]
    simp
  intro right
  have c := (right_iff_conj corrected_left).mp ((block_iff_matches ..).mp right)
  have cp := (conj_in_image ten killed c).pow 6
  rw [checks.2.1, isConj_one_right] at cp
  exact checks.2.2 cp

open Lean in
run_cmd do
  for n in [``same_exponents, ``opposite_blocks, ``join_at_right_word,
      ``strict_normal_closures, ``corrected_left, ``corrected_exponents,
      ``nine_readings, ``corrected_right_excluded] do
    unless (← collectAxioms n).all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}"

end AK3.Lift.SameMiddle
