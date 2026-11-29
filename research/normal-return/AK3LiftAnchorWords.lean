import AK3LiftOuterPowers

/-! Intermediate words in T = f rᵏ and A = [x,r], with arbitrary conjugates
of [T,A] or its inverse inserted anywhere. -/
namespace AK3.Lift.AnchorWords

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks AK3.SSeven.Endpoint
open SingleCorrection (dx)

/-- The pattern records T in its first letter and A in its second. -/
def word (k : ℤ) : F →* F := FreeGroup.lift fun i => if i = 0 then powerCandidate k else dx

abbrev errors (k : ℤ) := rowNormal ⁅powerCandidate k, dx⁆

private theorem cyclic_read {G : Type*} [Group G] (φ : F →* G) (z : G) (k a b : ℤ)
    (hT : φ (powerCandidate k) = z^a) (hA : φ dx = z^b) (w : F) {t : F} (ht : t ∈ errors k) :
    φ (word k w * t) = z^(a * ex w + b * ey w) := by
  have comm := ((Commute.refl z).zpow_left a).zpow_right b
  have ker : errors k ≤ φ.ker := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (by
      change φ ⁅powerCandidate k, dx⁆ = 1
      rw [map_commutatorElement,hT,hA,comm.commutator_eq]))
  rw [map_mul,MonoidHom.mem_ker.mp (ker ht),mul_one]
  induction w using FreeGroup.induction_on with
  | one => change φ (word k 1) = z^(a*0+b*0); simp
  | of i =>
    fin_cases i <;> simp [word,ex,ey,Class31Height.exponent,hT,hA]
  | inv_of i ih =>
    rw [map_inv,map_inv,ih,ex_inv,ey_inv,← zpow_neg]
    congr 1
    ring
  | mul u v hu hv =>
    rw [map_mul,map_mul,hu,hv,ex_mul,ey_mul,← zpow_add]
    congr 1
    ring

private theorem killed_self (v : F) : rowProjection v v = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton v))

/-- Exactly the patterns with signed T count ±1 are reachable in the first block. -/
theorem left_iff (k : ℤ) (w : F) {t : F} (ht : t ∈ errors k) :
    Block r f (word k w * t) ↔ ex w = 1 ∨ ex w = -1 := by
  constructor
  · intro left
    have height := left_height ((block_iff_matches ..).mp left)
    have read := cyclic_read yExp (Multiplicative.ofAdd (1 : ℤ)) k (-1) 0
      (by rw [powerCandidate,map_mul,map_zpow,show yExp r = 1 from by decide +kernel,one_zpow,mul_one]
          decide +kernel) (by decide +kernel) w ht
    have h := congrArg Multiplicative.toAdd read
    change ey (word k w * t) = _ at h
    have deg : ey (word k w * t) = -ex w := by simpa using h
    rw [deg] at height
    omega
  · intro count
    let π := rowProjection r
    have hT : π (powerCandidate k) = π f := by
      simp only [powerCandidate,map_mul,map_zpow,show π r = 1 from killed_self r,one_zpow,mul_one]
    have hA : π dx = 1 := by
      rw [SingleCorrection.dx,map_commutatorElement,show π r = 1 from killed_self r,
        commutatorElement_one_right]
    have read := cyclic_read π (π f) k 1 0 (by simpa using hT) (by simpa using hA) w ht
    simp only [one_mul,zero_mul,add_zero] at read
    apply (block_iff_matches ..).mpr
    rcases count with pos | neg
    · refine ⟨false,?_⟩
      change IsConj (π f) (π (word k w * t))
      rw [read,pos,zpow_one]
    · refine ⟨true,?_⟩
      change IsConj (π f⁻¹) (π (word k w * t))
      rw [read,neg,zpow_neg_one,map_inv]

/-- Every successful correction, of any shape, must differ from Aᵈ in the
quotient imposing T Aᵈ = 1, for each integer d. -/
theorem avoids_every_power {k : ℤ} (hk : k % 60 = 6) {c : F}
    (right : Block (powerCandidate k * c) r e) (d : ℤ) :
    let π := rowProjection (powerCandidate k * dx^d)
    π c ≠ π (dx^d) := by
  dsimp only
  intro same
  apply (SingleCorrection.all_powers hk d).2
  apply RowWords.block_of_killed _ right
  rw [map_mul,same,← map_mul]
  exact killed_self _

/-- At k = 6 a whole correction with cyclic image is excluded, even if its
individual factors do not have cyclic image. -/
theorem avoids_tested_cyclic {c : F} (right : Block (powerCandidate 6 * c) r e)
    (p : ℕ) (hp : p ∈ [2,3,5,7,11,13,17]) (d : ℤ) :
    c / dx^d ∉ rowNormal (dx^p) := by
  intro mem
  let v := c / dx^d
  have h : ¬ Block (powerCandidate 6 * (dx^(0 : ℤ) * v * dx^d)) r e := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (OuterPowers.square_corrections 0 d mem).2
    · exact (OuterPowers.cube_corrections 0 d mem).2
    · exact (OuterPowers.fifth_power_corrections 0 d mem).2
    · exact (OuterPowers.seventh_power_corrections 0 d mem).2
    · exact (OuterPowers.eleventh_power_corrections 0 d mem).2
    · exact (OuterPowers.thirteenth_power_corrections 0 d mem).2
    · exact (OuterPowers.seventeenth_power_corrections 0 d mem).2
  exact h (by simpa [v] using right)

/-- For an arbitrary finite product of ambient conjugates of A and A⁻¹, the
first block exists. The remaining question is conjugacy in the quotient by
that same middle word. -/
theorem arbitrary_correction (k : ℤ) {c : F} (hc : c ∈ rowNormal dx) :
    let u := powerCandidate k * c
    Block r f u ∧ (Block u r e ↔ IsConj (rowProjection u r) (rowProjection u e)) := by
  have sub : rowNormal dx ≤ MiddleCorrections.corrections :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr
      (Subgroup.subset_normalClosure (Set.mem_insert ..)))
  have left := MiddleCorrections.corrected_left k (sub hc)
  exact ⟨left,(block_iff_matches ..).trans (right_iff_conj ((block_iff_matches ..).mp left))⟩

/-- The open two-block question for arbitrary A-corrections, with both
necessary quotient tests imposed on the same correction. -/
theorem correction_question_iff :
    (∃ c ∈ rowNormal dx, Block r f (powerCandidate 6 * c) ∧ Block (powerCandidate 6 * c) r e) ↔
      ∃ c ∈ rowNormal dx,
        (∀ p ∈ [2,3,5,7,11,13,17], ∀ d : ℤ, c / dx^d ∉ rowNormal (dx^(p : ℕ))) ∧
        (∀ d : ℤ, let π := rowProjection (powerCandidate 6 * dx^d)
          π c ≠ π (dx^d)) ∧
        IsConj (rowProjection (powerCandidate 6 * c) r) (rowProjection (powerCandidate 6 * c) e) := by
  constructor
  · rintro ⟨c,hc,_,right⟩
    exact ⟨c,hc,avoids_tested_cyclic right,avoids_every_power (by decide) right,
      (arbitrary_correction 6 hc).2.mp right⟩
  · rintro ⟨c,hc,_,_,conj⟩
    obtain ⟨left,iff⟩ := arbitrary_correction 6 hc
    exact ⟨c,hc,left,iff.mpr conj⟩

/-- For any k, a successful pattern transfers to the single ordered word T Aᵈ. -/
theorem reduces_to_power (k : ℤ) (w : F) {t : F} (ht : t ∈ errors k)
    (left : Block r f (word k w * t)) (right : Block (word k w * t) r e) :
    Block (powerCandidate k * dx^(ex w * ey w)) r e := by
  let d := ex w * ey w
  let π := rowProjection (powerCandidate k * dx^d)
  have killed := killed_self (powerCandidate k * dx^d)
  change π (powerCandidate k * dx^d) = 1 at killed
  rw [map_mul,map_zpow] at killed
  have hT : π (powerCandidate k) = (π dx)^(-d) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left killed
  have read := cyclic_read π (π dx) k (-d) 1 hT (by simp) w ht
  apply RowWords.block_of_killed _ right
  change π (word k w * t) = 1
  rw [read]
  rcases (left_iff k w ht).mp left with h | h <;> simp [d,h]

/-- There is no two-block route through this whole family at k = 6 mod 60. -/
theorem blocked_words {k : ℤ} (hk : k % 60 = 6) (w : F) {t : F} (ht : t ∈ errors k)
    (left : Block r f (word k w * t)) : ¬ Block (word k w * t) r e :=
  fun right => (SingleCorrection.all_powers hk _).2 (reduces_to_power k w ht left right)

/-- Every conjugator given by a word in T and A is excluded for every interior power. -/
theorem conjugator_word {k : ℤ} (hk : k % 60 = 6) (w : F) (i j l : ℤ) :
    let g := word k w
    let u := powerCandidate k * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  let pattern := X * (Y^i * (w * Y^j * w⁻¹) * Y^l)
  have count : ex pattern = 1 := by simp [pattern,ex,Class31Height.exponent, X, Y, Verify.x, Verify.y]
  have left := (left_iff k pattern (t := 1) (Subgroup.one_mem _)).mpr (Or.inl count)
  have right := blocked_words hk pattern (Subgroup.one_mem _) left
  simpa only [pattern,map_mul,map_zpow,map_inv,mul_one,show word k X = powerCandidate k by simp [word,X,Verify.x],
    show word k Y = dx by simp [word,Y,Verify.y]] using And.intro left right

private def separates {n : ℕ} (p : ℕ) (x y : Equiv.Perm (Fin n)) : Prop :=
  let φ := FreeGroup.lift fun i : Fin 2 => if i = 0 then x else y
  let a := φ dx
  let b := φ (powerCandidate 6 * dx * (powerCandidate 6)⁻¹)
  a^p = 1 ∧ a*b ≠ b*a

private instance {n : ℕ} (p : ℕ) (x y : Equiv.Perm (Fin n)) : Decidable (separates p x y) := by
  unfold separates
  infer_instance

private theorem outside_of_separates {n p : ℕ} {x y : Equiv.Perm (Fin n)} (h : separates p x y) (d : ℤ) :
    (powerCandidate 6 * dx * (powerCandidate 6)⁻¹) / dx^d ∉ rowNormal (dx^p) := by
  let φ : F →* Equiv.Perm (Fin n) := FreeGroup.lift fun i => if i = 0 then x else y
  have ker : rowNormal (dx^p) ≤ φ.ker := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (by
    change φ (dx^p) = 1
    rw [map_pow]
    exact h.1))
  intro mem
  have killed := MonoidHom.mem_ker.mp (ker mem)
  rw [map_div,div_eq_one,map_zpow] at killed
  apply h.2
  change φ dx * φ (powerCandidate 6 * dx * (powerCandidate 6)⁻¹) = _
  rw [killed]
  exact ((Commute.refl (φ dx)).zpow_right d).eq

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
/-- T = f r⁶ passes all seven previous noncyclic-image tests as a conjugator. -/
theorem anchor_outside_cyclic (p : ℕ) (hp : p ∈ [2,3,5,7,11,13,17]) (d : ℤ) :
    (powerCandidate 6 * dx * (powerCandidate 6)⁻¹) / dx^d ∉ rowNormal (dx^p) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact outside_of_separates (n := 5) (x := [0,2,4].formPerm)
      (y := [1,4,3].formPerm) (by decide +kernel) d
  · exact outside_of_separates (n := 4) (x := [1,3].formPerm)
      (y := [0,3,2].formPerm) (by decide +kernel) d
  · exact outside_of_separates (n := 5) (x := [0,2,1,4].formPerm)
      (y := [0,2,3].formPerm) (by decide +kernel) d
  · exact outside_of_separates (n := 7) (x := [1,3,2,6,5,4].formPerm)
      (y := [0,3,5].formPerm) (by decide +kernel) d
  · exact outside_of_separates (n := 11) (x := [1,9].formPerm * [2,5,7,8,3,6].formPerm)
      (y := [0,2,7,4,8,6,10,1,9].formPerm) (by decide +kernel) d
  · exact outside_of_separates (n := 13) (x := [1,6,2,4].formPerm * [5,12].formPerm * [7,10,8,11,9].formPerm)
      (y := [0,11,12,5].formPerm * [2,9,10,6,3,7].formPerm) (by decide +kernel) d
  · exact outside_of_separates (n := 17) (x := [0,3].formPerm * [1,9,10,11,2,4,6,12,5,8,14,15].formPerm * [7,13].formPerm)
      (y := [0,3,4,6,2,5,8,9,14,16,13].formPerm * [7,10].formPerm) (by decide +kernel) d

open Lean in
run_cmd do
  for n in [``left_iff, ``avoids_every_power, ``avoids_tested_cyclic, ``arbitrary_correction, ``reduces_to_power,
      ``correction_question_iff, ``blocked_words, ``conjugator_word, ``anchor_outside_cyclic] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.AnchorWords
