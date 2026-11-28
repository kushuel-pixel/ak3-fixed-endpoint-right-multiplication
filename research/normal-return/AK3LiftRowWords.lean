import AK3LiftMiddleWord

/-! Intermediate words formed from the two starting rows in arbitrary order. -/
namespace AK3.Lift.RowWords
open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord AK3.SSeven.Endpoint

/-- In a pattern w, substitute the first row for X and the second row for Y.
Thus ex w and ey w are the signed counts of f and r in that pattern. -/
def fromRows : F →* F := FreeGroup.lift fun i => if i = 0 then f else r

theorem cyclic_image {G : Type*} [Group G] (φ : F →* G) (g : G) (a b : ℤ)
    (hf : φ f = g^a) (hr : φ r = g^b) (w : F) :
    φ (fromRows w) = g^(a*ex w + b*ey w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    rw [map_one,map_one]
    change 1 = g^(a*0 + b*0)
    simp
  | of i =>
    fin_cases i
    · change φ f = g^(a*1 + b*0)
      simpa using hf
    · change φ r = g^(a*0 + b*1)
      simpa using hr
  | inv_of i ih =>
    rw [map_inv,map_inv,ih,ex_inv,ey_inv,← zpow_neg]
    congr 1
    ring
  | mul u v hu hv =>
    rw [map_mul,map_mul,hu,hv,← zpow_add,ex_mul,ey_mul]
    congr 1
    ring

theorem row_height (w : F) : ey (fromRows w) = -ex w := by
  have h := cyclic_image yExp (Multiplicative.ofAdd (1 : ℤ)) (-1) 0
    (by decide +kernel) (by decide +kernel) w
  have eq := congrArg Multiplicative.toAdd h
  change ey (fromRows w) = _ at eq
  simpa using eq

private theorem killed_self (v : F) : rowProjection v v = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton v))

theorem left_iff (w : F) : Block r f (fromRows w) ↔ ex w = 1 ∨ ex w = -1 := by
  constructor
  · intro left
    have h := left_height ((block_iff_matches ..).mp left)
    rw [row_height] at h
    omega
  · intro h
    let π := rowProjection r
    have eq := cyclic_image π (π f) 1 0 (by simp) (by rw [zpow_zero]; exact killed_self r) w
    simp only [one_mul,zero_mul,add_zero] at eq
    apply (block_iff_matches ..).mpr
    rcases h with pos | neg
    · refine ⟨false,?_⟩
      change IsConj (π f) (π (fromRows w))
      rw [eq,pos,zpow_one]
    · refine ⟨true,?_⟩
      change IsConj (π f⁻¹) (π (fromRows w))
      rw [eq,neg,zpow_neg_one,map_inv]

/-- Killing u in the quotient by v lets a block fixing u descend to a block
fixing v, with the same two endpoints of the moving row. -/
theorem block_of_killed {u v a b : F} (killed : rowProjection v u = 1)
    (right : Block u a b) : Block v a b :=
  (block_iff_matches ..).mpr (matches_in_image (rowProjection v) killed ((block_iff_matches ..).mp right))

private theorem power_projection_f (k : ℤ) :
    rowProjection (powerCandidate k) f = (rowProjection (powerCandidate k) r)^(-k) := by
  let π := rowProjection (powerCandidate k)
  have killed := killed_self (powerCandidate k)
  change π (f*r^k) = 1 at killed
  rw [map_mul,map_zpow] at killed
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left killed

theorem killed_if_counts {w : F} {k : ℤ} (counts : ey w = k * ex w) :
    rowProjection (powerCandidate k) (fromRows w) = 1 := by
  let π := rowProjection (powerCandidate k)
  have hf := power_projection_f k
  have eq := cyclic_image π (π r) (-k) 1 hf (by simp) w
  rw [eq,counts]
  simp

/-- The error may involve arbitrary ambient conjugators. If it dies on
imposing [f,r] = 1, it dies in the quotient by each corresponding power candidate. -/
theorem power_of_commutator_error {k : ℤ} {u : F}
    (err : (powerCandidate k)⁻¹*u ∈ rowNormal ⁅f,r⁆) (right : Block u r e) :
    Block (powerCandidate k) r e := by
  let π := rowProjection (powerCandidate k)
  have hc : π ⁅f,r⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    change rowProjection (powerCandidate k) f * π r = π r * rowProjection (powerCandidate k) f
    rw [power_projection_f]
    exact ((Commute.refl (π r)).zpow_left (-k)).eq
  have sub : rowNormal ⁅f,r⁆ ≤ π.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hc)
  have killed := sub err
  change π ((powerCandidate k)⁻¹*u) = 1 at killed
  apply block_of_killed _ right
  simpa only [map_mul,map_inv,show π (powerCandidate k) = 1 from killed_self _,inv_one,one_mul] using killed

/-- Every successful two-block prefix through a word in the original rows
gives a successful prefix through the ordered power candidate with the same signed counts. -/
theorem reduces_to_power {w : F} (left : Block r f (fromRows w)) (right : Block (fromRows w) r e) :
    Block (powerCandidate (ex w * ey w)) r e := by
  apply block_of_killed _ right
  apply killed_if_counts
  rcases (left_iff w).mp left with h|h <;> simp [h]

/-- For this entire class of intermediate words, existence of a three-block
route is equivalent to the single right-block question for the power family. -/
theorem three_blocks_iff_power :
    (∃ w : F, Block r f (fromRows w) ∧ Block (fromRows w) r e ∧ Block e (fromRows w) f) ↔
      ∃ k : ℤ, Block (powerCandidate k) r e := by
  constructor
  · rintro ⟨w,left,right,_⟩
    exact ⟨_,reduces_to_power left right⟩
  · rintro ⟨k,right⟩
    refine ⟨X*Y^k,?_⟩
    have eq : fromRows (X*Y^k) = powerCandidate k := by rw [map_mul,map_zpow]; rfl
    rw [eq]
    have height := left_height (power_left k)
    exact ⟨(block_iff_matches ..).mpr (power_left k),right,ExitRow.finish_with_exit_fixed _ height.symm⟩

open Lean in
run_cmd do
  for n in [``row_height,``left_iff,``block_of_killed,``killed_if_counts,``power_of_commutator_error,``reduces_to_power,
      ``three_blocks_iff_power] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.RowWords
