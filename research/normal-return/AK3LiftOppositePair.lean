import AK3LiftInverseCorrection

/-! Oppositely signed B's around an arbitrary power of A in the same middle word. -/
namespace AK3.Lift.OppositePair

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx dy)
open PlacedCorrection (errors)
open Power54 (M)

set_option maxRecDepth 24000

def middle (k h j : ℤ) : F := powerCandidate k * (dy^h * dx^j * (dy^h)⁻¹)

private theorem left_block (k h j : ℤ) {m n : ℕ} {v : F} (hv : v ∈ errors m n) :
    Block r f (middle k h j * v) := by
  let C := MiddleCorrections.corrections
  have ha : dx ∈ C := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have hb : dy ∈ C := Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have sub : errors m n ≤ C := Subgroup.normalClosure_le_normal
    (Set.insert_subset (C.pow_mem ha m) (Set.singleton_subset_iff.mpr (C.pow_mem hb n)))
  unfold middle
  rw [mul_assoc]
  apply MiddleCorrections.corrected_left
  exact C.mul_mem (C.mul_mem (C.mul_mem (C.zpow_mem hb h) (C.zpow_mem ha j))
    (C.inv_mem (C.zpow_mem hb h))) (sub hv)

private structure Periods where
  r : ℕ
  a : ℕ
  b : ℕ
  sign : ℤ

private def forward : Periods := ⟨63,7,84,1⟩
private def backward : Periods := ⟨8,4,276,-1⟩

private def anchor {G : Type*} [Group G] (φ : F →* G) (s : Periods) (i : ℕ) : G :=
  φ (powerCandidate 6) * ((φ dy)^s.sign * (φ dx)^i * ((φ dy)^s.sign)⁻¹)

/-- In the quotient by the center the three powers are periodic. The
nonconjugacy needed by the block test is checked in the original group. -/
private theorem excludes {G : Type*} [Group G] (φ : F →* G) (s : Periods) (i : ℕ)
    (rp : (φ r)^s.r ∈ Subgroup.center G) (ap : (φ dx)^s.a ∈ Subgroup.center G)
    (bp : (φ dy)^s.b ∈ Subgroup.center G) (base : anchor φ s i ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e)) {k h j : ℤ} (hk : k % s.r = 6 % (s.r : ℤ))
    (hh : h % s.b = s.sign % s.b) (hj : j % s.a = i) {v : F} (hv : v ∈ errors s.a s.b) :
    ¬ Block (middle k h j * v) r e := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let ψ := q.comp φ
  have period (w : F) (n : ℕ) (hn : (φ w)^n ∈ Subgroup.center G) : (ψ w)^n = 1 := by
    change (q (φ w))^n = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hn
  have reduce (w : F) (n : ℕ) (hn : (φ w)^n ∈ Subgroup.center G) (x y : ℤ)
      (same : x % n = y % n) : (ψ w)^x = (ψ w)^y := by
    rw [zpow_eq_zpow_emod' x (period w n hn),zpow_eq_zpow_emod' y (period w n hn),same]
  have ker : errors s.a s.b ≤ ψ.ker := by
    apply Subgroup.normalClosure_le_normal
    apply Set.insert_subset
    · exact MonoidHom.mem_ker.mpr (by rw [map_pow]; exact period dx _ ap)
    · exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr (by rw [map_pow]; exact period dy _ bp))
  have mid : φ (middle k h j * v) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ (middle k h j * v) = 1
    have ref : ψ (middle 6 s.sign i) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      simpa only [middle,anchor,map_mul,map_inv,map_zpow,zpow_natCast,map_pow] using base
    simp only [middle,powerCandidate,map_mul,map_inv,map_zpow,show ψ v = 1 from ker hv,mul_one] at ref ⊢
    rw [reduce r _ rp _ _ hk,reduce dy _ bp _ _ hh,zpow_eq_zpow_emod' j (period dx _ ap)]
    change ψ f * (ψ r)^(6 : ℤ) * ((ψ dy)^s.sign * (ψ dx)^(j % s.a) * ((ψ dy)^s.sign)⁻¹) = 1
    rw [hj]
    exact ref
  intro right
  exact apart (central_image_test ((block_iff_matches ..).mp (left_block k h j hv))
    ((block_iff_matches ..).mp right) φ (fun w => (Subgroup.mem_center_iff.mp mid (φ w)).symm))

private structure Matrices where
  p : ℕ
  x : (M p)ˣ
  y : (M p)ˣ

private def action {G : Type*} [Group G] (x y : G) : F →* G :=
  FreeGroup.lift fun i => if i = 0 then x else y

private abbrev Scalar {p : ℕ} (g : (M p)ˣ) := (g : M p) = Matrix.scalar (Fin 2) ((g : M p) 0 0)

private inductive Probe where
  | matrices (d : Matrices)
  | permutations (rPeriod bPeriod : ℕ) (x y : Equiv.Perm (Fin 9))

private def Probe.Valid (v : Probe) (s : Periods) (i : ℕ) : Prop :=
  match v with
  | .matrices d =>
    let φ := action d.x d.y
    Scalar ((φ r)^s.r) ∧ Scalar ((φ dx)^s.a) ∧ Scalar ((φ dy)^s.b) ∧
      Scalar (anchor φ s i) ∧ (φ r : M d.p).trace ≠ (φ e : M d.p).trace
  | .permutations rp bp x y =>
    let φ := action x y
    rp ∣ s.r ∧ bp ∣ s.b ∧ (φ r)^rp = 1 ∧ (φ dx)^s.a = 1 ∧ (φ dy)^bp = 1 ∧
      anchor φ s i = 1 ∧ (φ e)^rp ≠ 1

private instance (v : Probe) (s : Periods) (i : ℕ) : Decidable (v.Valid s i) := by
  cases v <;> unfold Probe.Valid <;> infer_instance

private theorem Probe.excludes (v : Probe) (s : Periods) (i : ℕ) (cert : v.Valid s i)
    {k h j : ℤ} (hk : k % s.r = 6 % (s.r : ℤ)) (hh : h % s.b = s.sign % s.b)
    (hj : j % s.a = i) {t : F} (ht : t ∈ errors s.a s.b) : ¬ Block (middle k h j * t) r e := by
  cases v with
  | matrices d =>
    obtain ⟨rp,ap,bp,base,apart⟩ := cert
    exact OppositePair.excludes (action d.x d.y) s i (Power54.central_of_scalar rp)
      (Power54.central_of_scalar ap) (Power54.central_of_scalar bp) (Power54.central_of_scalar base)
      (fun c => apart (Power48.trace_of_conjugate c)) hk hh hj ht
  | permutations rp bp x y =>
    obtain ⟨dr,db,hr,ha,hb,base,apart⟩ := cert
    have lift {g : Equiv.Perm (Fin 9)} {m n : ℕ} (d : m ∣ n) (eq : g^m = 1) : g^n = 1 := by
      obtain ⟨z,rfl⟩ := d
      rw [pow_mul,eq,one_pow]
    have central {g : Equiv.Perm (Fin 9)} (eq : g = 1) : g ∈ Subgroup.center _ :=
      eq ▸ (Subgroup.center _).one_mem
    exact OppositePair.excludes (action x y) s i (central (lift dr hr)) (central ha) (central (lift db hb)) (central base)
      (fun c => apart (isConj_one_right.mp (hr ▸ c.pow rp))) hk hh hj ht

private def forwardThree : Matrices := ⟨7,
    ⟨!![0,6;1,1], !![1,1;6,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![1,6;0,1], !![1,1;0,1], by decide +kernel, by decide +kernel⟩⟩

private def backwardThree : Matrices := ⟨7,
    ⟨!![0,6;1,2], !![2,1;6,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![1,3;0,1], !![1,4;0,1], by decide +kernel, by decide +kernel⟩⟩

private def forwardProbes : Fin 7 → Probe := ![
  .permutations 9 1 ([1,3,6,7,2,5].formPerm * [4,8].formPerm)
    ([0,1,2].formPerm * [3,4,5].formPerm * [6,7,8].formPerm),
  .matrices ⟨13,
    ⟨!![0,12;1,2], !![2,1;12,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![0,12;1,5], !![5,1;12,0], by decide +kernel, by decide +kernel⟩⟩,
  .permutations 3 3 ([1,7,5,2,8,3].formPerm * [4,6].formPerm)
    ([0,1,2,3,4,5,6,7,8].formPerm),
  .matrices forwardThree,
  .permutations 7 4 ([2,4,5,3,6].formPerm)
    ([0,1,2,3,4,5,6].formPerm),
  .permutations 7 7 ([2,5,3,4,6].formPerm)
    ([0,1,2,3,4,5,6].formPerm),
  .permutations 3 7 ([0,1,4,3,7,6].formPerm * [2,5].formPerm)
    ([1,2,3,4,5,6,7].formPerm)]

private def backwardProbes : Fin 4 → Probe := ![
  .matrices ⟨47,
    ⟨!![0,46;1,23], !![23,1;46,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![21,25;1,46], !![46,22;46,21], by decide +kernel, by decide +kernel⟩⟩,
  .matrices ⟨17,
    ⟨!![0,16;1,2], !![2,1;16,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![10,2;0,12], !![12,15;0,10], by decide +kernel, by decide +kernel⟩⟩,
  .matrices ⟨7,
    ⟨!![0,6;1,2], !![2,1;6,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![1,1;0,1], !![1,6;0,1], by decide +kernel, by decide +kernel⟩⟩,
  .matrices backwardThree]

set_option maxHeartbeats 8000000 in
private theorem forward_valid (i : Fin 7) : (forwardProbes i).Valid forward i.val := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 8000000 in
private theorem backward_valid (i : Fin 4) : (backwardProbes i).Valid backward i.val := by
  fin_cases i <;> decide +kernel

private theorem family (s : Periods) (pos : 0 < s.a) (probes : Fin s.a → Probe)
    (checked : ∀ i, (probes i).Valid s i.val) {k h : ℤ}
    (hk : k % s.r = 6 % (s.r : ℤ)) (hh : h % s.b = s.sign % s.b)
    (j : ℤ) {t : F} (ht : t ∈ errors s.a s.b) :
    Block r f (middle k h j * t) ∧ ¬ Block (middle k h j * t) r e := by
  have ha : 0 < (s.a : ℤ) := by exact_mod_cast pos
  have lo := Int.emod_nonneg j (ne_of_gt ha)
  have hi := Int.emod_lt_of_pos j ha
  let i : Fin s.a := ⟨(j % s.a).toNat,by omega⟩
  exact ⟨left_block k h j ht,(probes i).excludes s i.val (checked i) hk hh (by dsimp [i]; omega) ht⟩

theorem forward_family {k h : ℤ} (hk : k % 63 = 6) (hh : h % 84 = 1) (j : ℤ) {t : F}
    (ht : t ∈ errors 7 84) :
    Block r f (middle k h j * t) ∧ ¬ Block (middle k h j * t) r e :=
  family forward (by decide) forwardProbes forward_valid hk hh j ht

theorem backward_family {k h : ℤ} (hk : k % 8 = 6) (hh : h % 276 = 275) (j : ℤ) {t : F}
    (ht : t ∈ errors 4 276) :
    Block r f (middle k h j * t) ∧ ¬ Block (middle k h j * t) r e :=
  family backward (by decide) backwardProbes backward_valid hk hh j ht

/-- With k fixed at six, both orientations fail for the same unbounded integer j. -/
theorem opposite_pair_at_six (j : ℤ) :
    (Block r f (middle 6 1 j) ∧ ¬ Block (middle 6 1 j) r e) ∧
    (Block r f (middle 6 (-1) j) ∧ ¬ Block (middle 6 (-1) j) r e) := by
  exact ⟨by simpa only [mul_one] using
    forward_family (k := 6) (h := 1) (by decide) (by decide) j (errors 7 84).one_mem,
    by simpa only [mul_one] using
      backward_family (k := 6) (h := -1) (by decide) (by decide) j (errors 4 276).one_mem⟩

/-- At j = 3 the two mod-7 actions distinguish the direction of conjugation.
Each gives a scalar middle image in exactly one of the two orientations. -/
theorem readings_at_three :
    let φ := action forwardThree.x forwardThree.y
    let ψ := action backwardThree.x backwardThree.y
    (φ (middle 6 1 3)).val = !![6,0;0,6] ∧ (φ (middle 6 (-1) 3)).val = !![6,3;3,4] ∧
    (φ r).val.trace = 5 ∧ (φ e).val.trace = 2 ∧
    (ψ (middle 6 1 3)).val = !![6,4;1,2] ∧ (ψ (middle 6 (-1) 3)).val = !![6,0;0,6] ∧
    (ψ r).val.trace = 4 ∧ (ψ e).val.trace = 6 := by
  dsimp only
  simp only [middle,map_mul,map_inv,map_zpow]
  decide +kernel

/-- When the interior exponent is a multiple of nine, the earlier pure-power
theorem allows any ambient conjugator and unrestricted exterior A-powers. -/
theorem arbitrary_conjugator_of_nine {k : ℤ} (hk : k % 60 = 6) (i q l : ℤ) (g : F) :
    let u := powerCandidate k * (dx^i * (g * dx^(9*q) * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  dsimp only
  let N := SingleCorrection.errors
  have ha : dx^(9 : ℕ) ∈ N := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have hpow : dx^(9*q) ∈ N := by
    rw [zpow_mul]
    exact N.zpow_mem ha q
  let w := (dx^l)⁻¹ * g
  have hidden : w * dx^(9*q) * w⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance _ hpow w
  have eq : dx^i * (g * dx^(9*q) * g⁻¹) * dx^l = dx^(i+l) * (w * dx^(9*q) * w⁻¹) := by
    simp only [w,zpow_add,mul_inv_rev,inv_inv]
    group
  rw [eq]
  exact SingleCorrection.all_powers_with_errors hk (i+l) hidden

open Lean in
run_cmd do
  for n in [``forward_family, ``backward_family, ``opposite_pair_at_six, ``readings_at_three,
      ``arbitrary_conjugator_of_nine] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.OppositePair
