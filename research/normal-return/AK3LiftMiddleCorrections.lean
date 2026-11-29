import AK3LiftSameMiddle

/-! All middle words for the exact three-block route, up to conjugation and inversion. -/
namespace AK3.Lift.MiddleCorrections

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord AK3.SSeven.Endpoint

/-- Arbitrary finite products of conjugates of the two commutators or their inverses. -/
abbrev corrections := Subgroup.normalClosure ({⁅X,r⁆, ⁅Y,r⁆} : Set F)
private abbrev π := QuotientGroup.mk' corrections
private abbrev xChar : F →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = (0 : Fin 2) then (1 : ℤ) else 0))

private theorem self_killed (v : F) : rowProjection v v = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

private theorem in_kernel {G : Type*} [Group G] (φ : F →* G)
    (hx : Commute (φ X) (φ r)) (hy : Commute (φ Y) (φ r)) : corrections ≤ φ.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro t (h | h)
  · subst t
    exact MonoidHom.mem_ker.mpr (by rw [map_commutatorElement,hx.commutator_eq])
  · have h' := Set.mem_singleton_iff.mp h
    subst t
    exact MonoidHom.mem_ker.mpr (by rw [map_commutatorElement,hy.commutator_eq])

private theorem central (w : F) : Commute (π w) (π r) := by
  have generator (a : F) (ha : ⁅a,r⁆ ∈ ({⁅X,r⁆, ⁅Y,r⁆} : Set F)) :
      Commute (π a) (π r) := by
    have killed : π ⁅a,r⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ha)
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at killed
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | of i =>
    fin_cases i
    · exact generator X (Set.mem_insert ..)
    · exact generator Y (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  | inv_of i ih => rw [map_inv]; exact ih.inv_left
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

/-- Once r is central, each conjugate of r contributes exactly one copy of r. -/
private theorem normal_image {w : F} (hw : w ∈ rowNormal r) : π w = (π r) ^ ex w := by
  change w ∈ Subgroup.closure (Group.conjugatesOfSet ({r} : Set F)) at hw
  induction hw using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b,hb,c⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain rfl : b = r := Set.mem_singleton_iff.mp hb
    obtain ⟨g,rfl⟩ := isConj_iff.mp c
    have degree : ex (g*r*g⁻¹) = 1 := by rw [ex_mul,ex_mul,ex_inv,ex_r]; omega
    rw [degree,zpow_one,map_mul,map_mul,map_inv,(central g).eq]
    group
  | one => change π 1 = (π r) ^ (0 : ℤ); simp
  | mul a b _ _ ha hb => rw [map_mul,ex_mul,zpow_add,ha,hb]
  | inv a _ ha => rw [map_inv,ex_inv,zpow_neg,ha]

/-- Exact test for the corrections, allowing arbitrary ambient conjugators. -/
theorem mem_iff (c : F) :
    c ∈ corrections ↔ rowProjection r c = 1 ∧ ex c = 0 := by
  constructor
  · intro hc
    have hr := self_killed r
    have comm (a : F) : Commute (rowProjection r a) (rowProjection r r) := by
      rw [hr]; exact Commute.one_right _
    exact ⟨in_kernel _ (comm X) (comm Y) hc,
      in_kernel xChar (Commute.all ..) (Commute.all ..) hc⟩
  · rintro ⟨killed,zero⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change π c = 1
    rw [normal_image ((QuotientGroup.eq_one_iff _).mp killed),zero,zpow_zero]

/-- At fixed orientation and quotient value no choice of exponent or correction
is needed: k is the x exponent sum, and c = (f*r^k)⁻¹*u. -/
theorem normalized_iff (u : F) (k : ℤ) :
    (rowProjection r u = rowProjection r f ∧ ex u = k) ↔
      (powerCandidate k)⁻¹ * u ∈ corrections := by
  have hp : rowProjection r (powerCandidate k) = rowProjection r f := by
    simp only [powerCandidate, map_mul, map_zpow, self_killed r, one_zpow, mul_one]
  have he : ex (powerCandidate k) = k := congrArg Prod.fst (SameMiddle.same_exponents k).1
  rw [mem_iff,map_mul,map_inv,hp,inv_mul_eq_one,ex_mul,ex_inv,he]
  constructor <;> rintro ⟨eq,degree⟩ <;> exact ⟨eq.symm,by omega⟩

/-- Each correction in the stated normal closure is realized by a first block. -/
theorem corrected_left (k : ℤ) {c : F} (hc : c ∈ corrections) :
    Block r f (powerCandidate k * c) := by
  have h : (powerCandidate k)⁻¹ * (powerCandidate k * c) ∈ corrections := by
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hc
  have left := ((normalized_iff _ k).mpr h).1
  exact (block_iff_matches ..).mpr ⟨false,left ▸ IsConj.refl _⟩

private theorem normalize_left {u : F} (left : Matches r f u) :
    ∃ v : F, rowProjection r v = rowProjection r f ∧ u ∈ rowNormal v := by
  obtain ⟨neg,h⟩ := left
  obtain ⟨z,hz⟩ := isConj_iff.mp h
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (rowNormal r) z
  let v := g⁻¹ * Class31Entry.flip u neg * g
  have back : u = g * Class31Entry.flip v neg * g⁻¹ := by
    cases neg <;> simp [v,Class31Entry.flip,mul_assoc]
  refine ⟨v,?_,?_⟩
  · cases neg <;> simp only [v,Class31Entry.flip,ite_true,ite_false,Bool.false_eq_true,
      map_mul,map_inv,← hz, mul_inv_rev,inv_inv] <;> group
  · apply (QuotientGroup.eq_one_iff _).mp
    change rowProjection v u = 1
    rw [back]
    cases neg <;> simp only [Class31Entry.flip,ite_true,ite_false,Bool.false_eq_true,
      map_mul,map_inv,self_killed v,inv_one,mul_one,mul_inv_cancel]

/-- This parameterization covers every three-block route. The same corrected
word is reached on the left and held fixed on the right. -/
theorem three_blocks_iff :
    ThreeBlocks ↔ ∃ (k : ℤ) (c : F), c ∈ corrections ∧ Block (powerCandidate k * c) r e := by
  constructor
  · intro route
    obtain ⟨u,left,right⟩ := ExitRow.three_blocks_iff_two_matches.mp route
    obtain ⟨v,same,hu⟩ := normalize_left left
    let k := ex v
    refine ⟨k, (powerCandidate k)⁻¹ * v, (normalized_iff v k).mp ⟨same,rfl⟩,?_⟩
    rw [← mul_assoc, mul_inv_cancel, one_mul]
    exact SameMiddle.transfer_block hu ((block_iff_matches ..).mpr right)
  · rintro ⟨k,c,hc,right⟩
    exact ExitRow.three_blocks_iff_two_matches.mpr
      ⟨_,(block_iff_matches ..).mp (corrected_left k hc),(block_iff_matches ..).mp right⟩

/-- Inside the known interval a successful correction must still be visible
after imposing the relation f*r^k = 1. -/
theorem must_survive {k : ℤ} (hk : |k| < 367567200) {c : F}
    (right : Block (powerCandidate k * c) r e) : rowProjection (powerCandidate k) c ≠ 1 := by
  intro killed
  apply (SameMiddle.opposite_blocks hk).1.2
  apply RowWords.block_of_killed _ right
  rw [map_mul, self_killed, killed, one_mul]

/-- The period-nine and period-ten probes at residue 6 in AK3LiftMiddleWord. -/
private def nine : F →* Equiv.Perm (Fin 9) :=
  FreeGroup.lift fun i => if i = 0 then [1,3,6,7,2,5].formPerm * [4,8].formPerm
    else [0,1,2].formPerm * [3,4,5].formPerm * [6,7,8].formPerm

private def ten : F →* Equiv.Perm (Fin 10) :=
  FreeGroup.lift fun i => if i = 0 then [0,3,1,6,7,4,9,5,2,8].formPerm
    else [1,2].formPerm * [3,4,5].formPerm * [6,7,8,9].formPerm

private theorem base_killed {G : Type*} [Group G] (φ : F →* G) {k : ℤ} (n : ℕ)
    (period : (φ r)^n = 1) (anchor : φ (powerCandidate 6) = 1)
    (residue : k % (n : ℤ) = 6) : φ (powerCandidate k) = 1 := by
  simp only [powerCandidate,map_mul,map_zpow] at anchor ⊢
  rw [zpow_eq_zpow_emod' k period,residue]
  exact anchor

private theorem blocked {G : Type*} [Group G] (φ : F →* G) {u : F} (killed : φ u = 1)
    (n : ℕ) (hr : (φ r)^n = 1) (he : (φ e)^n ≠ 1) : ¬ Block u r e := by
  intro path
  obtain ⟨neg,h⟩ := matches_in_image φ killed ((block_iff_matches ..).mp path)
  have p := h.pow n
  cases neg
  · change IsConj ((φ r)^n) ((φ e)^n) at p
    exact he (isConj_one_right.mp (hr ▸ p))
  · change IsConj ((φ r⁻¹)^n) ((φ e)^n) at p
    rw [map_inv, inv_pow, hr, inv_one, isConj_one_right] at p
    exact he p

private theorem nine_checks : (nine r)^9 = 1 ∧ nine (powerCandidate 6) = 1 ∧
    (nine e)^9 ≠ 1 ∧ nine ⁅Y,r⁆ = 1 ∧ (nine ⁅X,r⁆)^7 = 1 ∧ nine ⁅X,r⁆ ≠ 1 := by
  decide +kernel

/-- For k = 6 mod 9, even arbitrarily many conjugates of [y,r] and
[x,r]^7, in either orientation and any order, cannot give a successful correction. -/
theorem blocked_at_six {k : ℤ} (residue : k % 9 = 6) {c : F}
    (small : c ∈ Subgroup.normalClosure ({⁅Y,r⁆, ⁅X,r⁆^7} : Set F)) :
    ¬ Block (powerCandidate k * c) r e := by
  obtain ⟨period,anchor,dist,hy,hx,_⟩ := nine_checks
  have sub : Subgroup.normalClosure ({⁅Y,r⁆, ⁅X,r⁆^7} : Set F) ≤ nine.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro t (h | h)
    · subst t; exact hy
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact MonoidHom.mem_ker.mpr (by rw [map_pow,hx])
  apply blocked nine _ 9 period dist
  rw [map_mul,base_killed nine 9 period anchor residue,one_mul]
  exact sub small

/-- Neither commutator can be generated by conjugates of the other one.
The four-point probe reverses the distinction made by the nine-point probe. -/
theorem directions_independent :
    ⁅X,r⁆ ∉ rowNormal ⁅Y,r⁆ ∧ ⁅Y,r⁆ ∉ rowNormal ⁅X,r⁆ := by
  have separate {G : Type} [Group G] (φ : F →* G) {a b : F}
      (ha : φ a = 1) (hb : φ b ≠ 1) : b ∉ rowNormal a := by
    have h : rowNormal a ≤ φ.ker := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ha)
    exact fun inside => hb (h inside)
  let four : F →* Equiv.Perm (Fin 4) := FreeGroup.lift fun i =>
    if i = 0 then [0,2].formPerm * [1,3].formPerm else [2,3].formPerm
  exact ⟨separate nine nine_checks.2.2.2.1 nine_checks.2.2.2.2.2,
    separate four (by decide +kernel) (by decide +kernel)⟩

/-- A correction passing the nine-point necessary condition for k = 6 mod 90
still fails the right block in the ten-point probe. -/
theorem escapes_nine_only {k : ℤ} (residue : k % 90 = 6) :
    let c := ⁅X, r^10⁆
    Block r f (powerCandidate k * c) ∧ nine (powerCandidate k * c) ≠ 1 ∧
      ¬Block (powerCandidate k * c) r e := by
  dsimp only
  obtain ⟨p9,a9,_,_,_,_⟩ := nine_checks
  have p10 : (ten r)^10 = 1 := by decide +kernel
  have a10 : ten (powerCandidate 6) = 1 := by decide +kernel
  have d10 : (ten e)^10 ≠ 1 := by decide +kernel
  have b9 := base_killed nine 9 p9 a9 (k := k) (by omega)
  have b10 := base_killed ten 10 p10 a10 (k := k) (by omega)
  refine ⟨?_,?_,?_⟩
  · apply (block_iff_matches ..).mpr
    obtain ⟨neg,h⟩ := power_left k
    refine ⟨neg,?_⟩
    rw [map_mul, map_commutatorElement, map_pow, self_killed r, one_pow,
      commutatorElement_one_right, mul_one]
    exact h
  · rw [map_mul,b9,one_mul]
    decide +kernel
  · apply blocked ten _ 10 p10 d10
    rw [map_mul,b10,one_mul,map_commutatorElement,map_pow,p10,commutatorElement_one_right]

/-- A different nine-point action chosen to kill f*[x,r]. -/
private def twist : F →* Equiv.Perm (Fin 9) :=
  FreeGroup.lift fun i => if i = 0 then [0,2,7,5,1,3,4,6].formPerm
    else [2,3,4,5,6,7,8].formPerm

/-- An infinite family of corrections that genuinely work on the left and
are excluded on the right by the twist action. -/
theorem single_x_family {k j : ℤ} (hk : k % 6 = 0) (hj : j % 9 = 1) :
    Block r f (powerCandidate k * ⁅X,r⁆^j) ∧
      ¬ Block (powerCandidate k * ⁅X,r⁆^j) r e := by
  have checks : (twist r)^6 = 1 ∧ (twist ⁅X,r⁆)^9 = 1 ∧
      twist f * twist ⁅X,r⁆ = 1 ∧ (twist e)^6 ≠ 1 := by decide +kernel
  constructor
  · apply corrected_left
    exact corrections.zpow_mem (Subgroup.subset_normalClosure (Set.mem_insert ..)) j
  · apply blocked twist _ 6 checks.1 checks.2.2.2
    simp only [powerCandidate,map_mul,map_zpow]
    rw [zpow_eq_zpow_emod' k checks.1, zpow_eq_zpow_emod' j checks.2.1]
    change twist f * (twist r)^(k % 6) * (twist ⁅X,r⁆)^(j % 9) = 1
    rw [hk,hj,zpow_zero,mul_one,zpow_one]
    exact checks.2.2.1

/-- In particular the very same corrected word escapes both older probes at
residue 6 modulo 90, yet is excluded by the new nine-point action. -/
theorem escapes_both_still_blocked {k : ℤ} (residue : k % 90 = 6) :
    let u := powerCandidate k * ⁅X,r⁆
    Block r f u ∧ nine u ≠ 1 ∧ ten u ≠ 1 ∧ ¬ Block u r e := by
  have cert := single_x_family (k := k) (j := 1) (by omega) (by decide)
  simp only [zpow_one] at cert
  dsimp only
  have oldTen := base_killed ten 10 (by decide +kernel) (by decide +kernel) (k := k) (by omega)
  have oldNine := base_killed nine 9 nine_checks.1 nine_checks.2.1 (k := k) (by omega)
  refine ⟨cert.1,?_,?_,cert.2⟩
  · rw [map_mul,oldNine,one_mul]
    exact nine_checks.2.2.2.2.2
  · rw [map_mul,oldTen,one_mul]
    decide +kernel

open Lean in
run_cmd do
  for n in [``mem_iff, ``normalized_iff, ``corrected_left, ``three_blocks_iff, ``must_survive,
      ``blocked_at_six, ``directions_independent, ``escapes_nine_only, ``single_x_family,
      ``escapes_both_still_blocked] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.MiddleCorrections
