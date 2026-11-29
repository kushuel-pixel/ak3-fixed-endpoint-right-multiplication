import AK3LiftElevenMatrix
import AK3LiftSeventeenMatrix

/-! Unrestricted exterior powers of A around the conjugate of an interior A-power. -/
namespace AK3.Lift.OuterPowers

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx dy)
open Power54 (M)

set_option maxRecDepth 24000

/-- s = 1 puts B on the left of the interior power; s = -1 puts its inverse there. -/
def middle (s i j l : ℤ) : F :=
  powerCandidate 6 * (dx^i * (dy^s * dx^j * (dy^s)⁻¹) * dx^l)

private theorem conjugated_mem (g : F) (i j l : ℤ) :
    dx^i * (g * dx^j * g⁻¹) * dx^l ∈ MiddleCorrections.corrections := by
  let C := MiddleCorrections.corrections
  have ha : dx ∈ C := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have mid := Subgroup.Normal.conj_mem (H := C) inferInstance _ (C.zpow_mem ha j) g
  exact C.mul_mem (C.mul_mem (C.zpow_mem ha i) mid) (C.zpow_mem ha l)

private theorem conjugated_left (g : F) (i j l : ℤ) :
    Block r f (powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)) :=
  MiddleCorrections.corrected_left 6 (conjugated_mem g i j l)

theorem left_block (s i j l : ℤ) : Block r f (middle s i j l) :=
  conjugated_left (dy^s) i j l

private structure Residues where
  period : ℕ
  before : ℕ
  inside : ℕ
  after : ℕ

private def Residues.covers (a : Residues) (n i j l : ℕ) : Prop :=
  a.period ∣ n ∧ i % a.period = a.before ∧ j % a.period = a.inside ∧ l % a.period = a.after

private instance (a : Residues) (n i j l : ℕ) : Decidable (a.covers n i j l) := by
  unfold Residues.covers
  infer_instance

private def anchor {G : Type*} [Group G] (φ : F →* G) (s : ℤ) (a : Residues) : G :=
  φ (powerCandidate 6) *
    ((φ dx)^a.before * ((φ dy)^s * (φ dx)^a.inside * ((φ dy)^s)⁻¹) * (φ dx)^a.after)

private theorem central_power_error {G : Type*} [Group G] {m : ℕ} (φ : F →* G)
    (per : (φ dx)^m ∈ Subgroup.center G) {v : F} (hv : v ∈ Subgroup.normalClosure ({dx^m} : Set F)) :
    φ v ∈ Subgroup.center G := by
  have sub : Subgroup.normalClosure ({dx^m} : Set F) ≤ (Subgroup.center _).comap φ :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (by
      change φ (dx^m) ∈ Subgroup.center _
      rwa [map_pow]))
  exact sub hv

private theorem power_errors_le {m n : ℕ} (hm : m ∣ n) :
    Subgroup.normalClosure ({dx^n} : Set F) ≤ Subgroup.normalClosure ({dx^m} : Set F) := by
  obtain ⟨k,rfl⟩ := hm
  apply Subgroup.normalClosure_le_normal
  rw [Set.singleton_subset_iff,pow_mul]
  exact Subgroup.pow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) k

private theorem excludes_error {G : Type*} [Group G] (φ : F →* G) (s : ℤ) (a : Residues)
    (period : (φ dx)^a.period ∈ Subgroup.center G) (base : anchor φ s a ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e)) {i j l : ℤ}
    (hi : i % a.period = a.before) (hj : j % a.period = a.inside) (hl : l % a.period = a.after) :
    ∀ {v : F}, v ∈ Subgroup.normalClosure ({dx^a.period} : Set F) →
      Block r f (middle s i j l * v) → ¬ Block (middle s i j l * v) r e := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let ψ := q.comp φ
  have p : (ψ dx)^a.period = 1 := by
    change (q (φ dx))^a.period = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr period
  have reduce (z : ℤ) (d : ℕ) (hz : z % a.period = d) : (ψ dx)^z = (ψ dx)^d := by
    rw [zpow_eq_zpow_emod' z p]
    rw [hz,zpow_natCast]
  have mid : φ (middle s i j l) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ (middle s i j l) = 1
    have ref : q (anchor φ s a) = 1 := (QuotientGroup.eq_one_iff _).mpr base
    simp only [anchor,map_mul,map_pow,map_zpow,map_inv] at ref
    simp only [middle,map_mul,map_zpow,map_inv]
    rw [reduce i _ hi,reduce j _ hj,reduce l _ hl]
    exact ref
  intro v hv left right
  have prod := (Subgroup.center G).mul_mem mid (central_power_error φ period hv)
  exact apart (central_image_test ((block_iff_matches ..).mp left) ((block_iff_matches ..).mp right)
    φ (fun w => (Subgroup.mem_center_iff.mp (show φ (middle s i j l * v) ∈ Subgroup.center G by rwa [map_mul])
      (φ w)).symm))

private theorem excludes {G : Type*} [Group G] (φ : F →* G) (s : ℤ) (a : Residues)
    (period : (φ dx)^a.period ∈ Subgroup.center G) (base : anchor φ s a ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e)) {i j l : ℤ}
    (hi : i % a.period = a.before) (hj : j % a.period = a.inside) (hl : l % a.period = a.after) :
    ¬ Block (middle s i j l) r e := by
  simpa using excludes_error φ s a period base apart hi hj hl (v := 1) (Subgroup.one_mem _)
    (by simpa using left_block s i j l)

private def action {G : Type*} [Group G] (x y : G) : F →* G :=
  FreeGroup.lift fun i => if i = 0 then x else y

private def unit {p : ℕ} (x y : M p) (h : x*y = 1 := by decide +kernel)
    (h' : y*x = 1 := by decide +kernel) : (M p)ˣ := ⟨x,y,h,h'⟩

private inductive Probe where
  | matrices (p : ℕ) (x y : (M p)ˣ)
  | permutations (degree rPeriod : ℕ) (x y : Equiv.Perm (Fin degree))

private structure Test where
  residues : Residues
  probe : Probe

private abbrev Scalar {p : ℕ} (x : (M p)ˣ) := (x : M p) = Matrix.scalar (Fin 2) ((x : M p) 0 0)

private def Test.Valid (t : Test) (s : ℤ) : Prop := match t.probe with
  | .matrices _ x y =>
    let φ := action x y
    Scalar ((φ dx)^t.residues.period) ∧ Scalar (anchor φ s t.residues) ∧ (φ r).val.trace ≠ (φ e).val.trace
  | .permutations _ n x y =>
    let φ := action x y
    (φ dx)^t.residues.period = 1 ∧ anchor φ s t.residues = 1 ∧ (φ r)^n = 1 ∧ (φ e)^n ≠ 1

private instance (t : Test) (s : ℤ) : Decidable (t.Valid s) := by
  unfold Test.Valid
  split <;> infer_instance

private theorem central_of_one {G : Type*} [Group G] {v : G} (h : v = 1) :
    v ∈ Subgroup.center G := h ▸ (Subgroup.center _).one_mem

private theorem Test.blocks_error (t : Test) (s : ℤ) (cert : t.Valid s) {i j l : ℤ}
    (hi : i % t.residues.period = t.residues.before) (hj : j % t.residues.period = t.residues.inside)
    (hl : l % t.residues.period = t.residues.after) :
    ∀ {v : F}, v ∈ Subgroup.normalClosure ({dx^t.residues.period} : Set F) →
      Block r f (middle s i j l * v) → ¬ Block (middle s i j l * v) r e := by
  obtain ⟨a,v⟩ := t
  cases v with
  | matrices p x y =>
    obtain ⟨period,base,apart⟩ := cert
    exact excludes_error (action x y) s a (Power54.central_of_scalar period) (Power54.central_of_scalar base)
      (fun c => apart (Power48.trace_of_conjugate c)) hi hj hl
  | permutations _ n x y =>
    obtain ⟨period,base,rp,apart⟩ := cert
    exact excludes_error (action x y) s a (central_of_one period) (central_of_one base)
      (fun c => apart (isConj_one_right.mp (rp ▸ c.pow n))) hi hj hl

private theorem Test.blocks (t : Test) (s : ℤ) (cert : t.Valid s) {i j l : ℤ}
    (hi : i % t.residues.period = t.residues.before) (hj : j % t.residues.period = t.residues.inside)
    (hl : l % t.residues.period = t.residues.after) : ¬ Block (middle s i j l) r e := by
  simpa using t.blocks_error s cert hi hj hl (v := 1) (Subgroup.one_mem _) (by simpa using left_block s i j l)

private def leftX : (M 7)ˣ := unit !![0,6;1,2] !![2,1;6,0]
private def leftY : (M 7)ˣ := unit !![1,3;0,1] !![1,4;0,1]

private def rightX : (M 23)ˣ := unit !![0,18;1,5] !![1,1;9,0]
private def rightY : (M 23)ˣ := unit !![4,7;0,6] !![6,16;0,4]

private def forward : Fin 15 → Test := ![
  ⟨⟨3,2,1,0⟩, .matrices 7
    (unit !![0,6;1,1] !![1,1;6,0]) (unit !![1,3;0,1] !![1,4;0,1])⟩,
  ⟨⟨3,0,1,2⟩, .matrices 13
    (unit !![0,12;1,3] !![3,1;12,0]) (unit !![2,9;3,1] !![1,4;10,2])⟩,
  ⟨⟨3,0,1,1⟩, .matrices 23 rightX rightY⟩,
  ⟨⟨3,2,1,1⟩, .matrices 37
    (unit !![0,35;1,6] !![3,1;18,0]) (unit !![8,18;2,0] !![0,19;35,8])⟩,
  ⟨⟨3,1,1,1⟩, .matrices 67
    (unit !![0,66;1,14] !![14,1;66,0]) (unit !![39,12;0,55] !![55,55;0,39])⟩,
  ⟨⟨3,1,1,2⟩, .matrices 67
    (unit !![0,65;1,11] !![39,1;33,0]) (unit !![48,60;1,25] !![25,7;66,48])⟩,
  ⟨⟨3,1,1,0⟩, .matrices 173
    (unit !![0,171;1,3] !![88,1;86,0]) (unit !![166,88;0,74] !![74,85;0,166])⟩,
  ⟨⟨3,2,1,2⟩, .matrices 173
    (unit !![0,171;1,19] !![96,1;86,0]) (unit !![166,170;0,74] !![74,3;0,166])⟩,
  ⟨⟨6,0,1,3⟩, .matrices 13
    (unit !![0,11;1,3] !![8,1;6,0]) (unit !![12,5;1,7] !![7,8;12,12])⟩,
  ⟨⟨6,0,1,0⟩, .matrices 83
    (unit !![0,82;1,41] !![41,1;82,0]) (unit !![22,62;1,67] !![67,21;82,22])⟩,
  ⟨⟨6,3,1,3⟩, .matrices 179
    (unit !![0,178;1,3] !![3,1;178,0]) (unit !![147,170;1,45] !![45,9;178,147])⟩,
  ⟨⟨4,1,1,0⟩, .matrices 7 leftX leftY⟩,
  ⟨⟨4,3,1,0⟩, .matrices 23
    (unit !![0,22;1,8] !![8,1;22,0]) (unit !![10,2;1,21] !![21,21;22,10])⟩,
  ⟨⟨12,9,1,6⟩, .matrices 47
    (unit !![0,42;1,1] !![19,1;28,0]) (unit !![18,3;0,34] !![34,44;0,18])⟩,
  ⟨⟨4,3,1,2⟩, .permutations 10 6 ([0,1,5,3,6,4].formPerm) ([1,2,3,4,5,6,7].formPerm)⟩]

set_option maxHeartbeats 8000000 in
private theorem forward_valid (v : Fin 15) : (forward v).Valid (1) := by
  fin_cases v <;> decide +kernel

private theorem forward_covers : ∀ i l : Fin 12, ∃ v : Fin 15,
    (forward v).residues.covers 12 i.val 1 l.val := by decide +kernel

private def backward : Fin 12 → Test := ![
  ⟨⟨2,0,1,0⟩, .matrices 23
    (unit !![0,18;1,4] !![10,1;9,0]) (unit !![3,5;0,8] !![8,18;0,3])⟩,
  ⟨⟨2,0,1,1⟩, .matrices 223
    (unit !![0,220;1,21] !![7,1;74,0]) (unit !![96,160;0,151] !![151,63;0,96])⟩,
  ⟨⟨3,1,1,2⟩, .matrices 7
    (unit !![0,6;1,2] !![2,1;6,0]) (unit !![1,5;0,1] !![1,2;0,1])⟩,
  ⟨⟨3,0,1,1⟩, .matrices 17
    (unit !![0,14;1,8] !![14,1;11,0]) (unit !![5,9;1,2] !![2,8;16,5])⟩,
  ⟨⟨3,2,1,1⟩, .matrices 73
    (unit !![0,68;1,19] !![33,1;29,0]) (unit !![30,47;0,56] !![56,26;0,30])⟩,
  ⟨⟨3,2,1,2⟩, .matrices 73
    (unit !![0,72;1,32] !![32,1;72,0]) (unit !![14,44;2,22] !![22,29;71,14])⟩,
  ⟨⟨3,0,1,0⟩, .matrices 103
    (unit !![0,100;1,4] !![70,1;34,0]) (unit !![4,93;0,26] !![26,10;0,4])⟩,
  ⟨⟨3,0,1,2⟩, .matrices 149
    (unit !![0,148;1,48] !![48,1;148,0]) (unit !![123,71;4,75] !![75,78;145,123])⟩,
  ⟨⟨3,1,1,1⟩, .matrices 149
    (unit !![0,147;1,52] !![26,1;74,0]) (unit !![80,62;0,95] !![95,87;0,80])⟩,
  ⟨⟨3,2,1,0⟩, .matrices 239
    (unit !![0,232;1,82] !![80,1;34,0]) (unit !![181,30;1,86] !![86,209;238,181])⟩,
  ⟨⟨6,1,1,3⟩, .matrices 59
    (unit !![0,58;1,26] !![26,1;58,0]) (unit !![21,8;1,51] !![51,51;58,21])⟩,
  ⟨⟨6,1,1,0⟩, .permutations 10 10 ([0,5,1,6,4,8,2,7,3,9].formPerm) ([2,3,4].formPerm * [5,6,7,8,9].formPerm)⟩]

set_option maxHeartbeats 8000000 in
private theorem backward_valid (v : Fin 12) : (backward v).Valid (-1) := by
  fin_cases v <;> decide +kernel

private theorem backward_covers : ∀ i l : Fin 6, ∃ v : Fin 12,
    (backward v).residues.covers 6 i.val 1 l.val := by decide +kernel

private def residue {n : ℕ} (pos : 0 < (n : ℤ)) (z : ℤ) : Fin n :=
  ⟨(z % n).toNat,by have := Int.emod_lt_of_pos z pos; omega⟩

private theorem residue_val {n : ℕ} (pos : 0 < (n : ℤ)) (z : ℤ) :
    ((residue pos z).val : ℤ) = z % n := Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt pos))

private theorem Test.residues_of_cover {n a b c : ℕ} (t : Test)
    (hit : t.residues.covers n a b c) {i j l : ℤ} (hi : (a : ℤ) = i % n)
    (hj : (b : ℤ) = j % n) (hl : (c : ℤ) = l % n) :
    i % t.residues.period = t.residues.before ∧ j % t.residues.period = t.residues.inside ∧
    l % t.residues.period = t.residues.after := by
  obtain ⟨hd,h₁,h₂,h₃⟩ := hit
  have divides : (t.residues.period : ℤ) ∣ n := by exact_mod_cast hd
  have lift (z : ℤ) (x d : ℕ) (hx : (x : ℤ) = z % n) (h : x % t.residues.period = d) :
      z % t.residues.period = d := by
    have cast : (x : ℤ) % t.residues.period = d := by exact_mod_cast h
    rwa [hx,Int.emod_emod_of_dvd z divides] at cast
  exact ⟨lift i _ _ hi h₁,lift j _ _ hj h₂,lift l _ _ hl h₃⟩

private theorem Test.blocks_of_cover {n a b c : ℕ} (t : Test) {s : ℤ} (valid : t.Valid s)
    (hit : t.residues.covers n a b c) {i j l : ℤ} (hi : (a : ℤ) = i % n)
    (hj : (b : ℤ) = j % n) (hl : (c : ℤ) = l % n) : ¬ Block (middle s i j l) r e := by
  obtain ⟨x,y,z⟩ := t.residues_of_cover hit hi hj hl
  exact t.blocks s valid x y z

private theorem family {n k size : ℕ} (hn : 0 < (n : ℤ)) (s : ℤ) (tests : Fin size → Test)
    (valid : ∀ v, (tests v).Valid s)
    (cover : ∀ i l : Fin n, ∃ v, (tests v).residues.covers n i.val k l.val)
    (i j l : ℤ) (hj : j % n = k) : Block r f (middle s i j l) ∧ ¬ Block (middle s i j l) r e := by
  obtain ⟨v,hit⟩ := cover (residue hn i) (residue hn l)
  exact ⟨left_block s i j l,(tests v).blocks_of_cover (valid v) hit
    (residue_val hn i) hj.symm (residue_val hn l)⟩

/-- The two exterior exponents are independent and unbounded. -/
theorem forward_family (i j l : ℤ) (hj : j % 12 = 1) :
    Block r f (middle 1 i j l) ∧ ¬ Block (middle 1 i j l) r e :=
  family (n := 12) (by decide) 1 forward forward_valid forward_covers i j l hj

theorem backward_family (i j l : ℤ) (hj : j % 6 = 1) :
    Block r f (middle (-1) i j l) ∧ ¬ Block (middle (-1) i j l) r e :=
  family (n := 6) (by decide) (-1) backward backward_valid backward_covers i j l hj

theorem inner_one (i l : ℤ) :
    (Block r f (middle 1 i 1 l) ∧ ¬ Block (middle 1 i 1 l) r e) ∧
    (Block r f (middle (-1) i 1 l) ∧ ¬ Block (middle (-1) i 1 l) r e) :=
  ⟨forward_family i 1 l (by decide),backward_family i 1 l (by decide)⟩

private theorem only_pair {size : ℕ} (s : ℤ) (a : ℕ) (tests : Fin size → Test)
    (valid : ∀ v, (tests v).Valid s)
    (cover : ∀ i l : Fin 3, (i.val = a ∧ l.val = 0) ∨ ∃ v, (tests v).residues.covers 3 i.val 1 l.val)
    {i j l : ℤ} (hj : j % 3 = 1) (path : Block (middle s i j l) r e) :
    i % 3 = a ∧ l % 3 = 0 := by
  have pos : 0 < ((3 : ℕ) : ℤ) := by decide
  have hi := residue_val pos i
  have hl := residue_val pos l
  rcases cover (residue pos i) (residue pos l) with ⟨x,y⟩ | ⟨v,hit⟩
  · rw [x] at hi
    rw [y] at hl
    exact ⟨hi.symm,hl.symm⟩
  · exact False.elim ((tests v).blocks_of_cover (valid v) hit hi hj.symm hl path)

/-- At the coarser period of three, the only possible exterior residue pairs
for the two orientations are disjoint. The conditions here are necessary. -/
theorem necessary_outer_residues (i j l : ℤ) (hj : j % 3 = 1) :
    (Block (middle 1 i j l) r e → i % 3 = 0 ∧ l % 3 = 0) ∧
    (Block (middle (-1) i j l) r e → i % 3 = 1 ∧ l % 3 = 0) := by
  exact ⟨only_pair 1 0 forward forward_valid (by decide +kernel) hj,
    only_pair (-1) 1 backward backward_valid (by decide +kernel) hj⟩

private def reverseNine : F →* Equiv.Perm (Fin 9) := action
  ([1,5].formPerm * [2,7,8,4].formPerm * [3,6].formPerm)
  ([0,1,2,3,4,5,6,7,8].formPerm)

/-- For the reverse orientation, a nine-point action excludes the last
exterior pair (1,0) modulo three whenever the interior is 1 modulo three. -/
theorem backward_one_mod_three (i j l : ℤ) (hj : j % 3 = 1) :
    Block r f (middle (-1) i j l) ∧ ¬ Block (middle (-1) i j l) r e := by
  refine ⟨left_block ..,fun path => ?_⟩
  obtain ⟨hi,hl⟩ := (necessary_outer_residues i j l hj).2 path
  have apart (c : IsConj (reverseNine r) (reverseNine e)) : False :=
    Power22.nonconjugate_of_fixed (a := (reverseNine e)^2) (b := (reverseNine r)^2)
      (by decide +kernel) (p := 0) (by decide +kernel) (c.pow 2).symm
  exact excludes reverseNine (-1) ⟨3,1,1,0⟩ (central_of_one (by decide +kernel))
    (central_of_one (by decide +kernel)) apart hi hj hl path

private def parityAction : F →* (M 251)ˣ := action
  (unit !![0,249;1,94] !![47,1;125,0]) (unit !![216,229;0,43] !![43,22;0,216])

private theorem parity_readings :
    Scalar ((parityAction dx)^2) ∧ Scalar (parityAction (powerCandidate 6) * parityAction dx) ∧
    (parityAction r).val.trace ≠ (parityAction e).val.trace := by decide +kernel

/-- If Aᵐ has central image, so does every product of conjugates of Aᵐ
and its inverse. The exterior powers contribute only their sum. -/
private theorem central_inner_group {G : Type*} [Group G] {m a : ℕ} (φ : F →* G)
    (per : (φ dx)^m ∈ Subgroup.center G) (base : φ (powerCandidate 6) * (φ dx)^a ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e)) (i l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^m} : Set F)) (hs : (i+l) % m = a) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  dsimp only
  have inner := central_power_error φ per hv
  have outer := Power54.central_mul_zpow_at_residue base per hs
  have mid : φ (powerCandidate 6 * (dx^i * v * dx^l)) ∈ Subgroup.center _ := by
    simp only [map_mul,map_zpow]
    simpa only [zpow_add,mul_assoc,Subgroup.mem_center_iff.mp inner ((φ dx)^l)] using
      (Subgroup.center _).mul_mem outer inner
  let C := MiddleCorrections.corrections
  have ha : dx ∈ C := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have corrections : Subgroup.normalClosure ({dx^m} : Set F) ≤ C :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (C.pow_mem ha m))
  have left := MiddleCorrections.corrected_left 6
    (C.mul_mem (C.mul_mem (C.zpow_mem ha i) (corrections hv)) (C.zpow_mem ha l))
  exact ⟨left,fun right => apart (central_image_test
    ((block_iff_matches ..).mp left) ((block_iff_matches ..).mp right) φ
    (fun w => (Subgroup.mem_center_iff.mp mid (φ w)).symm))⟩

private theorem central_inner_errors {p m a : ℕ} (φ : F →* (M p)ˣ)
    (period : Scalar ((φ dx)^m)) (base : Scalar (φ (powerCandidate 6) * (φ dx)^a))
    (apart : (φ r).val.trace ≠ (φ e).val.trace) (i l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^m} : Set F)) (hs : (i+l) % m = a) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  central_inner_group φ (Power54.central_of_scalar period) (Power54.central_of_scalar base)
    (fun h => apart (Power48.trace_of_conjugate h)) i l hv hs

private theorem conjugated_power_mem {m : ℕ} (g : F) (j : ℤ) (hj : j % m = 0) :
    g * dx^j * g⁻¹ ∈ Subgroup.normalClosure ({dx^m} : Set F) := by
  let N := Subgroup.normalClosure ({dx^m} : Set F)
  have ha : dx^m ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
  obtain ⟨q,rfl⟩ := Int.dvd_of_emod_eq_zero hj
  rw [zpow_mul,zpow_natCast]
  exact Subgroup.Normal.conj_mem (H := N) inferInstance _ (N.zpow_mem ha q) g

private theorem central_inner_period {p m a : ℕ} (φ : F →* (M p)ˣ)
    (period : Scalar ((φ dx)^m)) (base : Scalar (φ (powerCandidate 6) * (φ dx)^a))
    (apart : (φ r).val.trace ≠ (φ e).val.trace) (g : F) (i j l : ℤ)
    (hj : j % m = 0) (hs : (i+l) % m = a) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  central_inner_errors φ period base apart i l (conjugated_power_mem g j hj) hs

/-- An even interior exponent disappears modulo the center, for every ambient conjugator. -/
theorem even_inner_odd_exterior (g : F) (i j l : ℤ) (hj : j % 2 = 0) (hs : (i+l) % 2 = 1) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  central_inner_period (a := 1) parityAction parity_readings.1 (by simpa using parity_readings.2.1)
    parity_readings.2.2 g i j l hj hs

private def probe49921 : F →* (M 49921)ˣ := action
  (unit !![0,20581;1,1] !![41446,1;8475,0])
  (unit !![28394,9845;35690,39372] !![20226,33764;23066,18162])

theorem even_sum_readings :
    ((probe49921 dx)^2).val = -1 ∧ probe49921 (powerCandidate 6) = 1 ∧
    (probe49921 r).val.trace = 46986 ∧ (probe49921 e).val.trace = 37373 := by decide +kernel

/-- The square can be conjugated by any ambient word, any number of times,
with either sign, and the exterior powers are unrestricted. -/
theorem square_corrections (i l : ℤ) {v : F} (hv : v ∈ Subgroup.normalClosure ({dx^(2 : ℕ)} : Set F)) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  by_cases odd : (i+l) % 2 = 1
  · exact central_inner_errors (a := 1) parityAction parity_readings.1 (by simpa using parity_readings.2.1)
      parity_readings.2.2 i l hv odd
  · exact central_inner_errors (m := 2) (a := 0) probe49921 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) i l hv (by omega)

/-- Includes j = 2 for both orientations and all exterior powers. -/
theorem even_inner (g : F) (i j l : ℤ) (hj : j % 2 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  square_corrections i l (conjugated_power_mem g j hj)

private def probe409 : F →* (M 409)ˣ := action
  (unit !![0,408;1,174] !![174,1;408,0]) (unit !![346,172;1,205] !![205,237;408,346])

/-- The two concrete placements in the handoff, in the actions that
exclude their respective exterior sums. -/
theorem inner_four_readings :
    (probe409 (middle 1 6 4 0)).val = -1 ∧
    (probe409 r).val.trace = 87 ∧ (probe409 e).val.trace = 303 ∧
    (Power54.probe47 (middle (-1) 4 4 0)).val = 1 ∧
    (Power54.probe47 r).val.trace = 29 ∧ (Power54.probe47 e).val.trace = 25 := by
  simp only [middle,map_mul,map_zpow,map_inv]
  decide +kernel

/-- For a multiple of four, every ambient conjugator and every exterior
placement pass the left block and fail the right block. -/
theorem four_dvd_inner (g : F) (i j l : ℤ) (hj : j % 4 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  by_cases odd : (i+l) % 2 = 1
  · exact even_inner_odd_exterior g i j l (by omega) odd
  by_cases zero : (i+l) % 4 = 0
  · exact central_inner_period (m := 4) (a := 0) Power54.probe47 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) g i j l hj zero
  · exact central_inner_period (m := 4) (a := 2) probe409 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) g i j l hj (by omega)

/-- In particular this covers both orientations in the j = 4 handoff. -/
theorem inner_four (s i l : ℤ) :
    Block r f (middle s i 4 l) ∧ ¬ Block (middle s i 4 l) r e :=
  four_dvd_inner (dy^s) i 4 l (by decide)

private def evenForward : Test :=
  ⟨⟨6,3,4,3⟩, .matrices 13
    (unit !![0,11;1,6] !![3,1;6,0]) (unit !![5,12;1,0] !![0,1;12,5])⟩

private def evenBackward : Test :=
  ⟨⟨6,1,4,3⟩, .matrices 13
    (unit !![0,12;1,3] !![3,1;12,0]) (unit !![12,8;1,4] !![4,5;12,12])⟩

private theorem refine_six (s : ℤ) (a b : ℕ) (test : Test) (valid : test.Valid s)
    (cover : ∀ i l : Fin 6, i.val % 3 = a → l.val % 3 = 0 → (i.val + l.val) % 2 = 0 →
      (i.val = b ∧ l.val = 0) ∨ test.residues.covers 6 i.val 4 l.val)
    {i j l : ℤ} (hj : j % 6 = 4) (coarse : i % 3 = a ∧ l % 3 = 0)
    (path : Block (middle s i j l) r e) : i % 6 = b ∧ l % 6 = 0 := by
  have parity : (i+l) % 2 = 0 := by
    by_contra h
    exact (even_inner_odd_exterior (dy^s) i j l (by omega) (by omega)).2 path
  have pos : 0 < ((6 : ℕ) : ℤ) := by decide
  have hi := residue_val pos i
  have hl := residue_val pos l
  rcases cover (residue pos i) (residue pos l) (by omega) (by omega) (by omega) with ⟨x,y⟩ | hit
  · rw [x] at hi
    rw [y] at hl
    exact ⟨hi.symm,hl.symm⟩
  · exact False.elim (test.blocks_of_cover valid hit hi hj.symm hl path)

/-- Necessary exterior residues for the whole interior class j = 4 modulo six. -/
theorem necessary_at_four (i j l : ℤ) (hj : j % 6 = 4) :
    (Block (middle 1 i j l) r e → i % 6 = 0 ∧ l % 6 = 0) ∧
    (Block (middle (-1) i j l) r e → i % 6 = 4 ∧ l % 6 = 0) := by
  have coarse := necessary_outer_residues i j l (by omega)
  exact ⟨fun path => refine_six 1 0 0 evenForward (by decide +kernel) (by decide +kernel) hj (coarse.1 path) path,
    fun path => refine_six (-1) 1 4 evenBackward (by decide +kernel) (by decide +kernel) hj (coarse.2 path) path⟩

private abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 3)

private def forwardGL3 : F →* M3ˣ := action
  ⟨!![0,0,1;1,0,0;0,1,2], !![0,1,0;1,0,1;1,0,0], by decide +kernel, by decide +kernel⟩
  ⟨!![0,2,0;0,0,1;2,2,2], !![1,2,2;2,0,0;0,1,0], by decide +kernel, by decide +kernel⟩

/-- The remaining forward pair modulo six gives the identity in GL(3,3);
the traces of r and e there are zero and one. -/
theorem forward_four_mod_six (i j l : ℤ) (hj : j % 6 = 4) :
    Block r f (middle 1 i j l) ∧ ¬ Block (middle 1 i j l) r e := by
  refine ⟨left_block ..,fun path => ?_⟩
  obtain ⟨hi,hl⟩ := (necessary_at_four i j l hj).1 path
  have traces : (forwardGL3 r).val.trace = 0 ∧ (forwardGL3 e).val.trace = 1 := by decide +kernel
  refine excludes forwardGL3 1 ⟨6,0,4,0⟩ (central_of_one (by decide +kernel))
    (central_of_one (by decide +kernel)) ?_ hi hj hl path
  intro c
  have eq := Power48.trace_of_conjugate c
  rw [traces.1,traces.2] at eq
  exact (by decide : (0 : ZMod 3) ≠ 1) eq

/-- Among forward interiors congruent to one modulo three, only seven
modulo twelve can still pass the second block. -/
theorem necessary_forward_one_mod_three (i j l : ℤ) (hj : j % 3 = 1)
    (path : Block (middle 1 i j l) r e) : j % 12 = 7 ∧ i % 3 = 0 ∧ l % 3 = 0 := by
  have h₁ : j % 12 ≠ 1 := fun h => (forward_family i j l h).2 path
  have h₄ : j % 6 ≠ 4 := fun h => (forward_four_mod_six i j l h).2 path
  exact ⟨by omega,(necessary_outer_residues i j l hj).1 path⟩

/-- Four exterior pairs modulo twelve escape the old forward tests at j = 7.
Each new certificate has projective A-period four. -/
private def seven : Fin 4 → Test := ![
  ⟨⟨4,3,3,0⟩, .permutations 7 4 ([1,3,2,6,4].formPerm) ([0,1,2,3,4,5,6].formPerm)⟩,
  ⟨⟨4,3,3,2⟩, .permutations 11 11 ([0,2,7,6,5,3,10,1,8,9,4].formPerm)
    ([0,1,2,3,4,5,6,7].formPerm * [8,9].formPerm)⟩,
  ⟨⟨4,1,3,0⟩, .matrices 7 (unit !![0,4;1,3] !![1,1;2,0]) (unit !![5,5;1,4] !![4,2;6,5])⟩,
  ⟨⟨4,1,3,2⟩, .permutations 10 4 ([1,3,6,2].formPerm * [4,8,7,9].formPerm)
    ([0,1,2].formPerm * [3,4,5].formPerm * [6,7,8].formPerm)⟩]

private theorem seven_valid (v : Fin 4) : (seven v).Valid 1 := by
  fin_cases v <;> decide +kernel

private theorem seven_covers : ∀ i l : Fin 12,
    (∃ v, (forward v).residues.covers 12 i.val 7 l.val) ∨
    (∃ v, (seven v).residues.covers 12 i.val 7 l.val) := by decide +kernel

/-- The last forward interior class left by necessary_forward_one_mod_three.
There is no bound on the exterior powers or the length of either block. -/
theorem forward_seven_mod_twelve (i j l : ℤ) (hj : j % 12 = 7) :
    Block r f (middle 1 i j l) ∧ ¬ Block (middle 1 i j l) r e := by
  have pos : 0 < ((12 : ℕ) : ℤ) := by decide
  refine ⟨left_block ..,?_⟩
  rcases seven_covers (residue pos i) (residue pos l) with ⟨v,hit⟩ | ⟨v,hit⟩
  · exact (forward v).blocks_of_cover (forward_valid v) hit (residue_val pos i) hj.symm (residue_val pos l)
  · exact (seven v).blocks_of_cover (seven_valid v) hit (residue_val pos i) hj.symm (residue_val pos l)

/-- Every interior congruent to one modulo three fails the right block in both orientations. -/
theorem both_one_mod_three (i j l : ℤ) (hj : j % 3 = 1) :
    (Block r f (middle 1 i j l) ∧ ¬ Block (middle 1 i j l) r e) ∧
    (Block r f (middle (-1) i j l) ∧ ¬ Block (middle (-1) i j l) r e) := by
  refine ⟨⟨left_block ..,fun path => ?_⟩,backward_one_mod_three i j l hj⟩
  exact (forward_seven_mod_twelve i j l (necessary_forward_one_mod_three i j l hj path).1).2 path

/-- The index is the exterior sum modulo seven. In each action A⁷ and
the corresponding exterior power multiplied on the left by f r⁶ are scalar. -/
private def sevenSumAction : Fin 7 → (p : ℕ) × (F →* (M p)ˣ) := ![
  ⟨337, action (unit !![0,336;1,20] !![20,1;336,0]) (unit !![323,296;3,105] !![105,41;334,323])⟩,
  ⟨29, action (unit !![0,28;1,13] !![13,1;28,0]) (unit !![9,3;1,23] !![23,26;28,9])⟩,
  ⟨13, action (unit !![0,12;1,2] !![2,1;12,0]) (unit !![5,2;1,11] !![11,11;12,5])⟩,
  ⟨727, action (unit !![0,726;1,6] !![6,1;726,0]) (unit !![183,253;2,551] !![551,474;725,183])⟩,
  ⟨43, action (unit !![0,42;1,4] !![4,1;42,0]) (unit !![42,36;2,13] !![13,7;41,42])⟩,
  ⟨13, action (unit !![0,12;1,4] !![4,1;12,0]) (unit !![5,12;1,0] !![0,1;12,5])⟩,
  ⟨97, action (unit !![0,96;1,11] !![11,1;96,0]) (unit !![84,5;2,29] !![29,92;95,84])⟩]

private theorem sevenSum_readings (d : Fin 7) :
    let φ := (sevenSumAction d).2
    Scalar ((φ dx)^7) ∧ Scalar (φ (powerCandidate 6) * (φ dx)^d.val) ∧
    (φ r).val.trace ≠ (φ e).val.trace := by
  fin_cases d <;> decide +kernel

/-- For a seventh-power insertion, only the exterior sum modulo seven is needed. -/
theorem seventh_power_corrections (i l : ℤ) {v : F} (hv : v ∈ Subgroup.normalClosure ({dx^(7 : ℕ)} : Set F)) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  have pos : 0 < ((7 : ℕ) : ℤ) := by decide
  let d := residue pos (i+l)
  obtain ⟨period,base,apart⟩ := sevenSum_readings d
  exact central_inner_errors (sevenSumAction d).2 period base apart i l hv (residue_val pos (i+l)).symm

/-- Every multiple of seven fails the second block, with arbitrary conjugator and exterior exponents. -/
theorem seven_dvd_inner (g : F) (i j l : ℤ) (hj : j % 7 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  seventh_power_corrections i l (conjugated_power_mem g j hj)

/-- The exterior sum modulo three selects an action in which both A³ and f r⁶ Aᵈ are scalar. -/
private def threeSumAction : Fin 3 → (p : ℕ) × (F →* (M p)ˣ) := ![
  ⟨31547, action (unit !![0,2016;1,1] !![8810,1;22737,0])
    (unit !![1060,5971;2,30488] !![28600,334;7978,30505])⟩,
  ⟨53, action (unit !![0,51;1,19] !![36,1;26,0]) (unit !![14,17;28,0] !![0,36;25,14])⟩,
  ⟨38281, action (unit !![0,28589;1,1] !![32700,1;5581,0])
    (unit !![328,26169;3,37954] !![16535,4141;19819,27900])⟩]

private theorem threeSum_readings (d : Fin 3) :
    let φ := (threeSumAction d).2
    Scalar ((φ dx)^3) ∧ Scalar (φ (powerCandidate 6) * (φ dx)^d.val) ∧
    (φ r).val.trace ≠ (φ e).val.trace := by
  fin_cases d <;> decide +kernel

/-- The middle correction may be any product of conjugates of A³ and its inverse. -/
theorem cube_corrections (i l : ℤ) {v : F} (hv : v ∈ Subgroup.normalClosure ({dx^(3 : ℕ)} : Set F)) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  have pos : 0 < ((3 : ℕ) : ℤ) := by decide
  let d := residue pos (i+l)
  obtain ⟨period,base,apart⟩ := threeSum_readings d
  exact central_inner_errors (threeSumAction d).2 period base apart i l hv (residue_val pos (i+l)).symm

/-- Every multiple of three fails the second block for every conjugator and all exterior powers. -/
theorem three_dvd_inner (g : F) (i j l : ℤ) (hj : j % 3 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  cube_corrections i l (conjugated_power_mem g j hj)

/-- Necessary conditions on the interior exponent for either orientation to pass. -/
theorem necessary_inner_exponent (i j l : ℤ)
    (path : Block (middle 1 i j l) r e ∨ Block (middle (-1) i j l) r e) :
    j % 6 = 5 ∧ j % 7 ≠ 0 := by
  have excluded (s : ℤ) (right : Block (middle s i j l) r e) :
      j % 2 ≠ 0 ∧ j % 3 ≠ 0 ∧ j % 7 ≠ 0 :=
    ⟨fun h => (even_inner (dy^s) i j l h).2 right,
     fun h => (three_dvd_inner (dy^s) i j l h).2 right,
     fun h => (seven_dvd_inner (dy^s) i j l h).2 right⟩
  obtain ⟨odd,three,seven⟩ := path.elim (excluded 1) (excluded (-1))
  have one : j % 3 ≠ 1 := fun h =>
    path.elim (both_one_mod_three i j l h).1.2 (both_one_mod_three i j l h).2.2
  exact ⟨by omega,seven⟩

/-- For each exterior sum modulo five, the selected action separates the traces of r and e. -/
private def fiveSumAction : Fin 5 → (p : ℕ) × (F →* (M p)ˣ) := ![
  ⟨239, action (unit !![0,232;1,80] !![148,1;34,0]) (unit !![130,44;5,169] !![169,195;234,130])⟩,
  ⟨89, action (unit !![0,86;1,29] !![69,1;59,0]) (unit !![57,2;2,36] !![36,87;87,57])⟩,
  ⟨29, action (unit !![0,27;1,10] !![5,1;14,0]) (unit !![14,28;1,0] !![0,1;28,14])⟩,
  ⟨79, action (unit !![0,78;1,17] !![17,1;78,0]) (unit !![29,27;2,70] !![70,52;77,29])⟩,
  ⟨109, action (unit !![0,107;1,35] !![72,1;54,0]) (unit !![27,87;1,84] !![84,22;108,27])⟩]

private theorem fiveSum_readings (d : Fin 5) :
    let φ := (fiveSumAction d).2
    Scalar ((φ dx)^5) ∧ Scalar (φ (powerCandidate 6) * (φ dx)^d.val) ∧
    (φ r).val.trace ≠ (φ e).val.trace := by
  fin_cases d <;> decide +kernel

/-- The middle correction may be any product of conjugates of A⁵ and its inverse. -/
theorem fifth_power_corrections (i l : ℤ) {v : F} (hv : v ∈ Subgroup.normalClosure ({dx^(5 : ℕ)} : Set F)) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  have pos : 0 < ((5 : ℕ) : ℤ) := by decide
  let d := residue pos (i+l)
  obtain ⟨period,base,apart⟩ := fiveSum_readings d
  exact central_inner_errors (fiveSumAction d).2 period base apart i l hv (residue_val pos (i+l)).symm

/-- Every multiple of five fails the second block for every conjugator and all exterior powers. -/
theorem five_dvd_inner (g : F) (i j l : ℤ) (hj : j % 5 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  fifth_power_corrections i l (conjugated_power_mem g j hj)

/-- Eight exterior pairs modulo three are excluded directly. The ninth pair (2,1)
splits into four modulo six, covered by the last four actions. -/
private def forwardFive : Fin 12 → Test := ![
  ⟨⟨3,0,2,0⟩, .matrices 67
    (unit !![0,66;1,14] !![14,1;66,0]) (unit !![24,4;1,3] !![3,63;66,24])⟩,
  ⟨⟨3,0,2,1⟩, .matrices 29
    (unit !![0,27;1,5] !![17,1;14,0]) (unit !![15,24;1,21] !![21,5;28,15])⟩,
  ⟨⟨3,0,2,2⟩, .matrices 71
    (unit !![0,64;1,35] !![5,1;10,0]) (unit !![11,14;3,62] !![62,57;68,11])⟩,
  ⟨⟨3,1,2,0⟩, .matrices 127
    (unit !![0,126;1,33] !![33,1;126,0]) (unit !![103,31;1,41] !![41,96;126,103])⟩,
  ⟨⟨3,1,2,1⟩, .matrices 661
    (unit !![0,660;1,142] !![142,1;660,0]) (unit !![544,388;1,330] !![330,273;660,544])⟩,
  ⟨⟨3,1,2,2⟩, .matrices 79
    (unit !![0,78;1,17] !![17,1;78,0]) (unit !![73,50;1,31] !![31,29;78,73])⟩,
  ⟨⟨3,2,2,0⟩, .matrices 19
    (unit !![0,17;1,8] !![4,1;9,0]) (unit !![12,5;1,10] !![10,14;18,12])⟩,
  ⟨⟨3,2,2,2⟩, .matrices 29
    (unit !![0,28;1,4] !![4,1;28,0]) (unit !![17,8;1,21] !![21,21;28,17])⟩,
  ⟨⟨6,2,5,4⟩, .matrices 23
    (unit !![0,22;1,8] !![8,1;22,0]) (unit !![11,0;1,21] !![21,0;22,11])⟩,
  ⟨⟨6,5,5,1⟩, .matrices 13
    (unit !![0,12;1,4] !![4,1;12,0]) (unit !![12,6;1,6] !![6,7;12,12])⟩,
  ⟨⟨6,2,5,1⟩, .permutations 9 12 ([2,3,4,5].formPerm * [6,7,8].formPerm)
    ([0,1,2,3].formPerm * [4,5,6].formPerm * [7,8].formPerm)⟩,
  ⟨⟨6,5,5,4⟩, .permutations 12 10 ([0,3,7,4,9,6,11,1,8,2].formPerm * [5,10].formPerm)
    ([0,1,2,3,4,5,6,7,8,9,10].formPerm)⟩]

set_option maxHeartbeats 8000000 in
private theorem forwardFive_valid (v : Fin 12) : (forwardFive v).Valid (1) := by
  fin_cases v <;> decide +kernel

private theorem forwardFive_covers : ∀ i l : Fin 6, ∃ v, (forwardFive v).residues.covers 6 i.val 5 l.val := by
  decide +kernel

/-- For the inverse conjugator the nine exterior pairs modulo three suffice. -/
private def backwardTwo : Fin 9 → Test := ![
  ⟨⟨3,0,2,0⟩, .matrices 19
    (unit !![0,18;1,5] !![5,1;18,0]) (unit !![18,14;1,4] !![4,5;18,18])⟩,
  ⟨⟨3,0,2,1⟩, .matrices 101
    (unit !![0,99;1,18] !![9,1;50,0]) (unit !![80,51;1,36] !![36,50;100,80])⟩,
  ⟨⟨3,0,2,2⟩, .matrices 41
    (unit !![0,38;1,10] !![17,1;27,0]) (unit !![38,33;1,16] !![16,8;40,38])⟩,
  ⟨⟨3,1,2,0⟩, .matrices 23
    (unit !![0,18;1,5] !![1,1;9,0]) (unit !![10,12;1,22] !![22,11;22,10])⟩,
  ⟨⟨3,1,2,1⟩, .matrices 19
    (unit !![0,17;1,8] !![4,1;9,0]) (unit !![12,5;1,10] !![10,14;18,12])⟩,
  ⟨⟨3,1,2,2⟩, .matrices 17
    (unit !![0,14;1,8] !![14,1;11,0]) (unit !![5,9;1,2] !![2,8;16,5])⟩,
  ⟨⟨3,2,2,0⟩, .matrices 29
    (unit !![0,27;1,1] !![15,1;14,0]) (unit !![0,14;2,12] !![12,15;27,0])⟩,
  ⟨⟨3,2,2,1⟩, .matrices 19
    (unit !![0,18;1,5] !![5,1;18,0]) (unit !![0,18;1,8] !![8,1;18,0])⟩,
  ⟨⟨3,2,2,2⟩, .matrices 13
    (unit !![0,12;1,3] !![3,1;12,0]) (unit !![2,9;3,1] !![1,4;10,2])⟩]

set_option maxHeartbeats 8000000 in
private theorem backwardTwo_valid (v : Fin 9) : (backwardTwo v).Valid (-1) := by
  fin_cases v <;> decide +kernel

private theorem backwardTwo_covers : ∀ i l : Fin 3, ∃ v, (backwardTwo v).residues.covers 3 i.val 2 l.val := by
  decide +kernel

/-- The last interior residue allowed by necessary_inner_exponent fails in both orientations. -/
theorem both_five_mod_six (i j l : ℤ) (hj : j % 6 = 5) :
    (Block r f (middle 1 i j l) ∧ ¬ Block (middle 1 i j l) r e) ∧
    (Block r f (middle (-1) i j l) ∧ ¬ Block (middle (-1) i j l) r e) :=
  ⟨family (n := 6) (by decide) 1 forwardFive forwardFive_valid forwardFive_covers i j l hj,
   family (n := 3) (by decide) (-1) backwardTwo backwardTwo_valid backwardTwo_covers i j l (by omega)⟩

/-- For either orientation, the same intermediate word can always be reached in the first block
and can never be held fixed while taking r to e in the second block. -/
theorem both_orientations (i j l : ℤ) :
    (Block r f (middle 1 i j l) ∧ ¬ Block (middle 1 i j l) r e) ∧
    (Block r f (middle (-1) i j l) ∧ ¬ Block (middle (-1) i j l) r e) := by
  by_cases h : j % 6 = 5
  · exact both_five_mod_six i j l h
  have excluded := fun path => h (necessary_inner_exponent i j l path).1
  exact ⟨⟨left_block ..,fun right => excluded (.inl right)⟩,
         ⟨left_block ..,fun right => excluded (.inr right)⟩⟩

/-- One eight-point action handles the three pairs with exterior sum one modulo three. -/
private def squaredEight : Probe := .permutations 8 6
  ([0,2,5,1,3,6,4,7].formPerm) ([0,1,2].formPerm * [3,4,5].formPerm)

private def squaredOne : Fin 9 → Test := ![
  ⟨⟨3,0,1,0⟩, .matrices 37
    (unit !![0,36;1,15] !![15,1;36,0]) (unit !![2,28;2,10] !![10,9;35,2])⟩,
  ⟨⟨3,0,1,1⟩, squaredEight⟩,
  ⟨⟨3,0,1,2⟩, .matrices 37
    (unit !![0,36;1,6] !![6,1;36,0]) (unit !![34,21;1,5] !![5,16;36,34])⟩,
  ⟨⟨3,1,1,0⟩, squaredEight⟩,
  ⟨⟨3,1,1,1⟩, .matrices 167
    (unit !![0,166;1,83] !![83,1;166,0]) (unit !![128,73;1,118] !![118,94;166,128])⟩,
  ⟨⟨3,1,1,2⟩, .matrices 31
    (unit !![0,30;1,10] !![10,1;30,0]) (unit !![12,15;1,22] !![22,16;30,12])⟩,
  ⟨⟨3,2,1,0⟩, .matrices 89
    (unit !![0,88;1,10] !![10,1;88,0]) (unit !![25,19;1,72] !![72,70;88,25])⟩,
  ⟨⟨3,2,1,1⟩, .matrices 61
    (unit !![0,59;1,28] !![14,1;30,0]) (unit !![46,49;1,17] !![17,12;60,46])⟩,
  ⟨⟨3,2,1,2⟩, squaredEight⟩]

set_option maxHeartbeats 8000000 in
private theorem squaredOne_valid (v : Fin 9) : (squaredOne v).Valid 2 := by
  fin_cases v <;> decide +kernel

/-- Conjugating by B² excludes every exterior placement at j = 1, and at every integer j ≡ 1 mod 3. -/
theorem squared_one_mod_three (i j l : ℤ) (hj : j % 3 = 1) :
    Block r f (middle 2 i j l) ∧ ¬ Block (middle 2 i j l) r e :=
  family (n := 3) (by decide) 2 squaredOne squaredOne_valid (by decide +kernel) i j l hj

private def squaredFive : Fin 11 → Test := ![
  ⟨⟨3,0,2,0⟩, .matrices 67
    (unit !![0,65;1,26] !![13,1;33,0]) (unit !![14,57;2,13] !![13,10;65,14])⟩,
  ⟨⟨3,0,2,1⟩, .matrices 349
    (unit !![0,347;1,70] !![35,1;174,0]) (unit !![255,155;1,132] !![132,194;348,255])⟩,
  ⟨⟨3,1,2,0⟩, .matrices 73
    (unit !![0,72;1,35] !![35,1;72,0]) (unit !![33,53;3,69] !![69,20;70,33])⟩,
  ⟨⟨3,1,2,1⟩, .matrices 17
    (unit !![0,14;1,6] !![2,1;11,0]) (unit !![13,1;1,8] !![8,16;16,13])⟩,
  ⟨⟨3,1,2,2⟩, .permutations 9 2 ([0,1,3].formPerm * [2,5,7,4,6,8].formPerm) ([0,1,2].formPerm * [3,4,5].formPerm * [6,7,8].formPerm)⟩,
  ⟨⟨3,2,2,0⟩, .matrices 7
    (unit !![0,4;1,1] !![5,1;2,0]) (unit !![6,3;1,3] !![3,4;6,6])⟩,
  ⟨⟨3,2,2,1⟩, .matrices 73
    (unit !![0,68;1,22] !![19,1;29,0]) (unit !![66,67;1,32] !![32,6;72,66])⟩,
  ⟨⟨3,2,2,2⟩, .matrices 13
    (unit !![0,12;1,3] !![3,1;12,0]) (unit !![2,9;3,1] !![1,4;10,2])⟩,
  ⟨⟨6,0,5,2⟩, .matrices 157
    (unit !![0,155;1,57] !![107,1;78,0]) (unit !![119,84;1,68] !![68,73;156,119])⟩,
  ⟨⟨6,3,5,2⟩, .matrices 83
    (unit !![0,81;1,17] !![50,1;41,0]) (unit !![64,19;3,45] !![45,64;80,64])⟩,
  ⟨⟨6,3,5,5⟩, .matrices 23
    (unit !![0,18;1,11] !![16,1;9,0]) (unit !![17,10;3,14] !![14,13;20,17])⟩]

set_option maxHeartbeats 8000000 in
private theorem squaredFive_valid (v : Fin 11) : (squaredFive v).Valid 2 := by
  fin_cases v <;> decide +kernel

private theorem squaredFive_covers : ∀ i l : Fin 6, (i.val = 0 ∧ l.val = 5) ∨
    ∃ v, (squaredFive v).residues.covers 6 i.val 5 l.val := by decide +kernel

/-- The sole exterior pair left modulo six after testing B² against the other interior residues. -/
theorem necessary_squared_conjugator (i j l : ℤ) (right : Block (middle 2 i j l) r e) :
    j % 6 = 5 ∧ j % 5 ≠ 0 ∧ j % 7 ≠ 0 ∧ i % 6 = 0 ∧ l % 6 = 5 := by
  have odd : j % 2 ≠ 0 := fun h => (even_inner (dy^(2 : ℤ)) i j l h).2 right
  have three : j % 3 ≠ 0 := fun h => (three_dvd_inner (dy^(2 : ℤ)) i j l h).2 right
  have one : j % 3 ≠ 1 := fun h => (squared_one_mod_three i j l h).2 right
  have hj : j % 6 = 5 := by omega
  refine ⟨hj,fun h => (five_dvd_inner (dy^(2 : ℤ)) i j l h).2 right,
    fun h => (seven_dvd_inner (dy^(2 : ℤ)) i j l h).2 right,?_⟩
  have pos : 0 < ((6 : ℕ) : ℤ) := by decide
  have hi := residue_val pos i
  have hl := residue_val pos l
  rcases squaredFive_covers (residue pos i) (residue pos l) with ⟨x,y⟩ | ⟨v,hit⟩
  · rw [x] at hi
    rw [y] at hl
    exact ⟨hi.symm,hl.symm⟩
  · exact False.elim ((squaredFive v).blocks_of_cover (squaredFive_valid v) hit hi hj.symm hl right)

/-- In this action A has order three and B has order seven. The images of r and e
have the same order but only e has a fixed point. -/
private def squaredSixteen : F →* Equiv.Perm (Fin 16) := action
  ([0,5,10,8,15,2,6,13,1,4,11,9,14,3,7,12].formPerm)
  ([0,3,4].formPerm * [1,2,5].formPerm * [6,9,11].formPerm * [7,8,10].formPerm *
    [12,13].formPerm * [14,15].formPerm)

/-- The remaining exterior pair is excluded even when the conjugating exponent varies modulo seven. -/
private theorem sixteen_error (s i j l : ℤ)
    (hs : s % 7 = 2) (hi : i % 3 = 0) (hj : j % 3 = 2) (hl : l % 3 = 2) :
    ∀ {v : F}, v ∈ Subgroup.normalClosure ({dx^(3 : ℕ)} : Set F) →
      Block r f (middle s i j l * v) → ¬ Block (middle s i j l * v) r e := by
  have bp : (squaredSixteen dy)^(7 : ℕ) = 1 := by decide +kernel
  have bs : (squaredSixteen dy)^s = (squaredSixteen dy)^(2 : ℤ) := by
    rw [zpow_eq_zpow_emod' s bp]
    exact congrArg (fun z : ℤ => (squaredSixteen dy)^z) hs
  have base : anchor squaredSixteen s ⟨3,0,2,2⟩ = 1 := by
    unfold anchor
    rw [bs]
    decide +kernel
  have apart : ¬ IsConj (squaredSixteen r) (squaredSixteen e) :=
    Power22.nonconjugate_of_fixed (by decide +kernel) (p := 4) (by decide +kernel)
  intro v hv
  exact excludes_error squaredSixteen s ⟨3,0,2,2⟩ (central_of_one (by decide +kernel))
    (central_of_one base) apart hi hj hl hv

theorem two_mod_seven_obstruction (s i j l : ℤ)
    (hs : s % 7 = 2) (hi : i % 3 = 0) (hj : j % 3 = 2) (hl : l % 3 = 2) :
    Block r f (middle s i j l) ∧ ¬ Block (middle s i j l) r e := by
  refine ⟨left_block ..,?_⟩
  simpa using sixteen_error s i j l hs hi hj hl (v := 1) (Subgroup.one_mem _) (by simpa using left_block s i j l)

/-- The entire coset of each B² middle word modulo the normal closure of A⁶
passes the first block and fails the second. -/
theorem squared_conjugator_errors (i j l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^(6 : ℕ)} : Set F)) :
    Block r f (middle 2 i j l * v) ∧ ¬ Block (middle 2 i j l * v) r e := by
  let g := dy^(2 : ℤ)
  let z := (g * dx^j * g⁻¹) * (dx^l * v * (dx^l)⁻¹)
  have form : middle 2 i j l * v = powerCandidate 6 * (dx^i * z * dx^l) := by
    dsimp only [middle,g,z]
    group
  have mem {m : ℕ} (hm : m ∣ 6) (hj : j % m = 0) : z ∈ Subgroup.normalClosure ({dx^m} : Set F) :=
    Subgroup.mul_mem _ (conjugated_power_mem g j hj)
      (Subgroup.Normal.conj_mem (H := Subgroup.normalClosure ({dx^m} : Set F)) inferInstance _ (power_errors_le hm hv) _)
  by_cases even : j % 2 = 0
  · rw [form]; exact square_corrections i l (mem (by decide) even)
  by_cases three : j % 3 = 0
  · rw [form]; exact cube_corrections i l (mem (by decide) three)
  let C := MiddleCorrections.corrections
  have ha : dx ∈ C := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have le : Subgroup.normalClosure ({dx^(6 : ℕ)} : Set F) ≤ C :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (C.pow_mem ha 6))
  have left : Block r f (middle 2 i j l * v) := by
    unfold middle
    rw [mul_assoc]
    exact MiddleCorrections.corrected_left 6 (C.mul_mem (conjugated_mem g i j l) (le hv))
  refine ⟨left,?_⟩
  have pos : 0 < ((6 : ℕ) : ℤ) := by decide
  have hi := residue_val pos i
  have hl := residue_val pos l
  have blocks {b : ℕ} (t : Test) (valid : t.Valid 2)
      (hit : t.residues.covers 6 (residue pos i).val b (residue pos l).val) (hj : j % 6 = b) :
      ¬ Block (middle 2 i j l * v) r e := by
    obtain ⟨x,y,z'⟩ := t.residues_of_cover hit hi hj.symm hl
    exact t.blocks_error 2 valid x y z' (power_errors_le hit.1 hv) left
  rcases (show j % 6 = 1 ∨ j % 6 = 5 by omega) with hj | hj
  · have cover : ∀ a c : Fin 6, ∃ k, (squaredOne k).residues.covers 6 a.val 1 c.val := by decide +kernel
    obtain ⟨k,hit⟩ := cover (residue pos i) (residue pos l)
    exact blocks _ (squaredOne_valid k) hit hj
  · rcases squaredFive_covers (residue pos i) (residue pos l) with ⟨x,y⟩ | ⟨k,hit⟩
    · rw [x] at hi
      rw [y] at hl
      exact sixteen_error 2 i j l (by decide) (by omega) (by omega) (by omega) (power_errors_le (by decide) hv) left
    · exact blocks _ (squaredFive_valid k) hit hj

/-- With conjugator B², every interior and exterior placement fails the second block. -/
theorem squared_conjugator (i j l : ℤ) :
    Block r f (middle 2 i j l) ∧ ¬ Block (middle 2 i j l) r e := by
  simpa using squared_conjugator_errors i j l (v := 1) (Subgroup.one_mem _)

/-- Each of the 66 base points has two sheets. A set bit interchanges the sheets above that point. -/
private abbrev ElevenBase := Fin 6 × Fin 11

private def onSheets (σ : Equiv.Perm ElevenBase) (mask : Fin 6 → ℕ) :
    Equiv.Perm (ElevenBase × Bool) :=
  let flip (a : ElevenBase) (b : Bool) := xor b ((mask a.1).testBit a.2.val)
  { toFun := fun (a,b) => (σ a,flip a b)
    invFun := fun (a,b) => (σ.symm a,flip (σ.symm a) b)
    left_inv := by rintro ⟨a,b⟩; simp [flip]
    right_inv := by rintro ⟨a,b⟩; simp [flip] }

private def sheetX : Equiv.Perm ElevenBase where
  toFun := fun (k,t) => (k+1,if k = 5 then 2*t else t)
  invFun := fun (k,t) => (k-1,if k = 0 then 6*t else t)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def sheetY : Equiv.Perm ElevenBase :=
  let c : Fin 6 → Fin 11 := ![2,6,9,10,9,9]
  { toFun := fun (k,t) => (k,2*t+c k)
    invFun := fun (k,t) => (k,6*(t-c k))
    left_inv := by decide +kernel
    right_inv := by decide +kernel }

private def elevenSheets : F →* Equiv.Perm (ElevenBase × Bool) := action
  (onSheets sheetX ![0,0,0,0,0,1]) (onSheets sheetY ![233,935,905,1214,1727,817])

private theorem elevenSheets_readings :
    (elevenSheets dx)^11 = 1 ∧ elevenSheets (powerCandidate 6) * (elevenSheets dx)^5 = 1 ∧
    (elevenSheets e)^60 = 1 ∧ ((elevenSheets r)^60) ((0,0),false) = ((0,0),true) := by
  decide +kernel

/-- The entries are indexed by the residue of the exterior sum; the period is eleven. -/
private def eleven : Fin 9 → Fin 11 × Probe := ![
  ⟨0, .matrices 241 (unit !![0,240;1,27] !![27,1;240,0]) (unit !![116,189;1,172] !![172,52;240,116])⟩,
  ⟨2, .permutations 12 24 ([0,2,6,8,5,10,3,7,4,9,11,1].formPerm)
    ([0,1,2,3,4,5].formPerm * [6,7,8,9].formPerm)⟩,
  ⟨3, .matrices 463 (unit !![0,460;1,17] !![160,1;154,0]) (unit !![300,186;1,388] !![388,277;462,300])⟩,
  ⟨4, .matrices 131 (unit !![0,129;1,54] !![27,1;65,0]) (unit !![43,27;3,8] !![8,104;128,43])⟩,
  ⟨6, .matrices 131 (unit !![0,129;1,43] !![87,1;65,0]) (unit !![99,6;1,53] !![53,125;130,99])⟩,
  ⟨7, .matrices 23 (unit !![0,22;1,4] !![4,1;22,0]) (unit !![6,15;3,0] !![0,8;20,6])⟩,
  ⟨8, .matrices 43 (unit !![0,41;1,2] !![1,1;21,0]) (unit !![16,32;3,41] !![41,11;40,16])⟩,
  ⟨9, .matrices 1033 (unit !![0,1032;1,433] !![433,1;1032,0]) (unit !![475,54;1,957] !![957,979;1032,475])⟩,
  ⟨10, .matrices 23 (unit !![0,22;1,10] !![10,1;22,0]) (unit !![14,1;2,15] !![15,22;21,14])⟩]

private theorem eleven_valid (v : Fin 9) :
    (Test.mk ⟨11,(eleven v).1.val,0,0⟩ (eleven v).2).Valid 0 := by
  fin_cases v <;> decide +kernel

private theorem inner_probe (p : Probe) {m a : ℕ}
    (valid : (Test.mk ⟨m,a,0,0⟩ p).Valid 0) (i l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^m} : Set F)) (hs : (i+l) % m = a) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  cases p with
  | matrices _ x y =>
    obtain ⟨period,base,apart⟩ := valid
    exact central_inner_errors (action x y) period (by simpa [anchor] using base) apart i l hv hs
  | permutations _ n x y =>
    obtain ⟨period,base,rp,ep⟩ := valid
    exact central_inner_group (action x y) (central_of_one period)
      (central_of_one (by simpa [anchor] using base)) (fun c => ep (isConj_one_right.mp (rp ▸ c.pow n)))
      i l hv hs

private theorem apart_of_moved_power {T : Type*} {r' e' : Equiv.Perm T} {n : ℕ} {x y : T}
    (ep : e'^n = 1) (moved : (r'^n) x = y) (ne : x ≠ y) : ¬ IsConj r' e' := by
  intro c
  have hc := c.pow n
  rw [ep] at hc
  have rp : r'^n = 1 := isConj_one_right.mp hc.symm
  rw [rp] at moved
  exact ne moved

/-- For these ten exterior sums the middle correction may be any product of conjugates
of A¹¹ and its inverse. -/
theorem eleven_power_corrections (i l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^(11 : ℕ)} : Set F))
    (h₁ : (i+l) % 11 ≠ 1) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  have pos : 0 < ((11 : ℕ) : ℤ) := by decide
  let d := residue pos (i+l)
  have hd : (d.val : ℤ) = (i+l) % 11 := residue_val pos (i+l)
  have cover : ∀ a : Fin 11, a = 1 ∨ a = 5 ∨ ∃ k, (eleven k).1 = a := by decide +kernel
  rcases cover d with h | h | ⟨k,h⟩
  · exact False.elim (h₁ (hd.symm.trans (by rw [h]; decide)))
  · have hs : (i+l) % (11 : ℤ) = 5 := hd.symm.trans (by rw [h]; decide)
    obtain ⟨period,base,ep,moved⟩ := elevenSheets_readings
    have apart := apart_of_moved_power (r' := elevenSheets r) (e' := elevenSheets e)
      (n := 60) (x := ((0,0),false)) (y := ((0,0),true)) ep moved (by decide)
    exact central_inner_group elevenSheets (central_of_one period) (central_of_one base) apart i l hv hs
  · exact inner_probe (eleven k).2 (eleven_valid k) i l hv (by rw [h]; exact hd.symm)

theorem eleven_dvd_inner (g : F) (i j l : ℤ) (hj : j % 11 = 0)
    (h₁ : (i+l) % 11 ≠ 1) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  eleven_power_corrections i l (conjugated_power_mem g j hj) h₁

/-- All exterior sums are excluded, including one modulo eleven. -/
theorem eleventh_power_corrections (i l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^(11 : ℕ)} : Set F)) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  by_cases hs : (i+l) % 11 = 1
  · obtain ⟨G,inst,φ,period,base,apart⟩ := ElevenCertificate.witness
    exact central_inner_group (m := 11) (a := 1) φ (central_of_one period)
      (central_of_one (by simpa only [pow_one] using base)) apart i l hv hs
  · exact eleven_power_corrections i l hv hs

/-- Every multiple of eleven fails the second block for every conjugator. -/
theorem eleven_dvd_inner_all (g : F) (i j l : ℤ) (hj : j % 11 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  eleventh_power_corrections i l (conjugated_power_mem g j hj)

/-- The interior exponent of any word in this family passing the right block is coprime to 2310. -/
theorem necessary_coprime_2310 (g : F) (i j l : ℤ)
    (right : Block (powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)) r e) :
    Nat.Coprime j.natAbs 2310 := by
  have atPrime (p : ℕ) (hp : Nat.Prime p) (exclude : j % p = 0 → False) : Nat.Coprime j.natAbs p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => exclude (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr h)))).symm
  change Nat.Coprime j.natAbs (2 * 3 * 5 * 7 * 11)
  simp only [Nat.coprime_mul_iff_right]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact atPrime 2 (by decide) (fun h => (even_inner g i j l h).2 right)
  · exact atPrime 3 (by decide) (fun h => (three_dvd_inner g i j l h).2 right)
  · exact atPrime 5 (by decide) (fun h => (five_dvd_inner g i j l h).2 right)
  · exact atPrime 7 (by decide) (fun h => (seven_dvd_inner g i j l h).2 right)
  · exact atPrime 11 (by decide) (fun h => (eleven_dvd_inner_all g i j l h).2 right)

/-- Indexed by the exterior sum modulo thirteen. The permutation entry is the action on
the projective line over the field of 25 elements. -/
private def thirteen : Fin 13 → Probe := ![
  .matrices 53 (unit !![0,52;1,23] !![23,1;52,0]) (unit !![0,26;2,14] !![14,27;51,0]),
  .matrices 1117 (unit !![0,1116;1,491] !![491,1;1116,0]) (unit !![725,964;2,716] !![716,153;1115,725]),
  .matrices 79 (unit !![0,78;1,37] !![37,1;78,0]) (unit !![19,62;1,74] !![74,17;78,19]),
  .matrices 53 (unit !![0,52;1,26] !![26,1;52,0]) (unit !![49,50;1,27] !![27,3;52,49]),
  .matrices 79 (unit !![0,76;1,28] !![62,1;26,0]) (unit !![47,16;2,36] !![36,63;77,47]),
  .matrices 79 (unit !![0,78;1,10] !![10,1;78,0]) (unit !![19,66;3,77] !![77,13;76,19]),
  .permutations 26 2
    ([0,12,16,2,20,22,24,17,3,7,19,25].formPerm * [1,11,6,5,23,15,4,21,14,13,8,18].formPerm)
    ([0,12,5,8,6,4,11,16,2,25,14,20].formPerm * [1,10,9,23,24,15,3,13,21,17,18,7].formPerm),
  .matrices 13 (unit !![0,12;1,5] !![5,1;12,0]) (unit !![7,5;1,12] !![12,8;12,7]),
  .matrices 53 (unit !![0,51;1,7] !![30,1;26,0]) (unit !![28,25;1,35] !![35,28;52,28]),
  .matrices 13 (unit !![0,12;1,3] !![3,1;12,0]) (unit !![5,10;1,10] !![10,3;12,5]),
  .matrices 181 (unit !![0,179;1,74] !![37,1;90,0]) (unit !![137,1;2,111] !![111,180;179,137]),
  .matrices 53 (unit !![0,52;1,8] !![8,1;52,0]) (unit !![16,26;2,0] !![0,27;51,16]),
  .matrices 13 (unit !![0,11;1,2] !![1,1;6,0]) (unit !![12,2;3,6] !![6,11;10,12])]

set_option maxHeartbeats 8000000 in
private theorem thirteen_valid (d : Fin 13) :
    (Test.mk ⟨13,d.val,0,0⟩ (thirteen d)).Valid 0 := by
  fin_cases d <;> decide +kernel

/-- An arbitrary product of conjugates of A¹³ or its inverse is allowed in the middle. -/
theorem thirteenth_power_corrections (i l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^(13 : ℕ)} : Set F)) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  have pos : 0 < ((13 : ℕ) : ℤ) := by decide
  let d := residue pos (i+l)
  exact inner_probe (thirteen d) (thirteen_valid d) i l hv (residue_val pos (i+l)).symm

/-- Every multiple of thirteen fails the second block for every conjugating word. -/
theorem thirteen_dvd_inner (g : F) (i j l : ℤ) (hj : j % 13 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  thirteenth_power_corrections i l (conjugated_power_mem g j hj)

/-- A necessary condition on the interior exponent for an arbitrary conjugating word. -/
theorem necessary_coprime_30030 (g : F) (i j l : ℤ)
    (right : Block (powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)) r e) :
    Nat.Coprime j.natAbs 30030 := by
  change Nat.Coprime j.natAbs (2310 * 13)
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨necessary_coprime_2310 g i j l right, ?_⟩
  apply Nat.Coprime.symm
  apply (show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr
  intro hd
  exact (thirteen_dvd_inner g i j l (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr hd))).2 right

/-- The twelve exterior sums detected by traces of two-dimensional matrices. -/
private def seventeen : Fin 12 → Fin 17 × Probe := ![
  ⟨0, .matrices 307 (unit !![0,305;1,133] !![220,1;153,0]) (unit !![24,216;2,82] !![82,91;305,24])⟩,
  ⟨1, .matrices 443 (unit !![0,442;1,73] !![73,1;442,0]) (unit !![426,420;2,159] !![159,23;441,426])⟩,
  ⟨2, .matrices 17 (unit !![0,14;1,4] !![7,1;11,0]) (unit !![1,13;4,2] !![2,4;13,1])⟩,
  ⟨3, .matrices 67 (unit !![0,65;1,20] !![10,1;33,0]) (unit !![65,8;1,29] !![29,59;66,65])⟩,
  ⟨5, .matrices 101 (unit !![0,99;1,36] !![18,1;50,0]) (unit !![73,68;1,30] !![30,33;100,73])⟩,
  ⟨6, .matrices 239 (unit !![0,238;1,85] !![85,1;238,0]) (unit !![198,223;1,47] !![47,16;238,198])⟩,
  ⟨9, .matrices 17 (unit !![0,16;1,2] !![2,1;16,0]) (unit !![13,11;2,7] !![7,6;15,13])⟩,
  ⟨10, .matrices 67 (unit !![0,65;1,14] !![7,1;33,0]) (unit !![30,9;1,45] !![45,58;66,30])⟩,
  ⟨11, .matrices 67 (unit !![0,65;1,10] !![5,1;33,0]) (unit !![52,41;1,24] !![24,26;66,52])⟩,
  ⟨12, .matrices 577 (unit !![0,572;1,170] !![34,1;346,0]) (unit !![60,491;2,26] !![26,86;575,60])⟩,
  ⟨13, .matrices 17 (unit !![0,14;1,4] !![7,1;11,0]) (unit !![8,4;2,16] !![16,13;15,8])⟩,
  ⟨14, .matrices 67 (unit !![0,66;1,15] !![15,1;66,0]) (unit !![32,23;1,51] !![51,44;66,32])⟩]

set_option maxHeartbeats 8000000 in
private theorem seventeen_valid (k : Fin 12) :
    (Test.mk ⟨17,(seventeen k).1.val,0,0⟩ (seventeen k).2).Valid 0 := by
  fin_cases k <;> decide +kernel

/-- Every insertion from the normal closure of A¹⁷ fails the second block. -/
theorem seventeenth_power_corrections (i l : ℤ) {v : F}
    (hv : v ∈ Subgroup.normalClosure ({dx^(17 : ℕ)} : Set F)) :
    let u := powerCandidate 6 * (dx^i * v * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  have pos : 0 < ((17 : ℕ) : ℤ) := by decide
  let d := residue pos (i+l)
  have hd : (d.val : ℤ) = (i+l) % 17 := residue_val pos (i+l)
  have cover : ∀ a : Fin 17, (∃ k, (seventeen k).1 = a) ∨
      ∃ k, SeventeenCertificate.exterior k = a := by decide +kernel
  rcases cover d with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact inner_probe (seventeen k).2 (seventeen_valid k) i l hv (by rw [hk]; exact hd.symm)
  · obtain ⟨G,inst,φ,period,anchor,apart⟩ := SeventeenCertificate.witness k
    exact central_inner_group φ (central_of_one period) (central_of_one anchor) apart i l hv
      (by rw [hk]; exact hd.symm)

/-- Every multiple of seventeen fails the second block for every conjugating word. -/
theorem seventeen_dvd_inner (g : F) (i j l : ℤ) (hj : j % 17 = 0) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e :=
  seventeenth_power_corrections i l (conjugated_power_mem g j hj)

/-- A necessary condition on the interior exponent for an arbitrary conjugating word. -/
theorem necessary_coprime_510510 (g : F) (i j l : ℤ)
    (right : Block (powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)) r e) :
    Nat.Coprime j.natAbs 510510 := by
  change Nat.Coprime j.natAbs (30030 * 17)
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨necessary_coprime_30030 g i j l right, ?_⟩
  apply Nat.Coprime.symm
  apply (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr
  intro hd
  exact (seventeen_dvd_inner g i j l (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr hd))).2 right

private theorem cyclic_image_block {m : ℕ}
    (exclude : ∀ (i l : ℤ) {v : F}, v ∈ Subgroup.normalClosure ({dx^m} : Set F) →
      let u := powerCandidate 6 * (dx^i * v * dx^l)
      Block r f u ∧ ¬ Block u r e)
    (g : F) (i j l k : ℤ)
    (hg : (g * dx * g⁻¹) / dx^k ∈ Subgroup.normalClosure ({dx^m} : Set F)) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  let H := Subgroup.normalClosure ({dx^m} : Set F)
  let π := QuotientGroup.mk' H
  have base : π (g*dx*g⁻¹) = π (dx^k) := by
    apply div_eq_one.mp
    rw [← map_div]
    exact (QuotientGroup.eq_one_iff _).mpr hg
  have power : π (g*dx^j*g⁻¹) = π (dx^(k*j)) := calc
    _ = (π (g*dx*g⁻¹))^j := by rw [← map_zpow, conj_zpow]
    _ = _ := by rw [base,map_zpow,map_zpow,zpow_mul]
  let v := (g*dx^j*g⁻¹) / dx^(k*j)
  have hv : v ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π ((g*dx^j*g⁻¹) / dx^(k*j)) = 1
    rw [map_div]
    exact div_eq_one.mpr power
  have h := exclude i (k*j+l) hv
  dsimp only at h ⊢
  simpa only [v,div_eq_mul_inv,zpow_add, mul_assoc,inv_mul_cancel_left] using h

/-- If conjugation sends A to a power of A modulo the normal closure of Aᵖ for
any tested prime p, every interior exponent is excluded, including one. -/
theorem cyclic_image_conjugator (p : ℕ) (hp : p ∈ [2,3,5,7,11,13,17]) (g : F) (i j l k : ℤ)
    (hg : (g * dx * g⁻¹) / dx^k ∈ Subgroup.normalClosure ({dx^p} : Set F)) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  apply cyclic_image_block (m := p) ?_ g i j l k hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact square_corrections
  · exact cube_corrections
  · exact fifth_power_corrections
  · exact seventh_power_corrections
  · exact eleventh_power_corrections
  · exact thirteenth_power_corrections
  · exact seventeenth_power_corrections

/-- Move just one exterior A from left to right, leaving both signed counts fixed. -/
theorem placement_readings :
    let φ := action leftX leftY
    let ψ := action rightX rightY
    (φ (middle 1 1 1 0)).val = !![1,0;0,1] ∧ (φ (middle 1 0 1 1)).val = !![2,6;2,3] ∧
    (φ r).val.trace = 4 ∧ (φ e).val.trace = 6 ∧
    (ψ (middle 1 1 1 0)).val = !![9,17;0,6] ∧ (ψ (middle 1 0 1 1)).val = !![13,0;0,13] ∧
    (ψ r).val.trace = 7 ∧ (ψ e).val.trace = 6 := by
  dsimp only
  simp only [middle,map_mul,map_zpow,map_inv]
  decide +kernel

open Lean in
run_cmd do
  for n in [``left_block, ``forward_family, ``backward_family, ``inner_one,
      ``necessary_outer_residues, ``even_inner_odd_exterior, ``necessary_at_four,
      ``backward_one_mod_three, ``four_dvd_inner, ``inner_four, ``inner_four_readings, ``forward_four_mod_six,
      ``necessary_forward_one_mod_three, ``forward_seven_mod_twelve, ``both_one_mod_three,
      ``seventh_power_corrections, ``seven_dvd_inner, ``even_sum_readings, ``square_corrections, ``even_inner,
      ``cube_corrections, ``three_dvd_inner, ``necessary_inner_exponent,
      ``fifth_power_corrections, ``five_dvd_inner, ``both_five_mod_six, ``both_orientations,
      ``squared_one_mod_three, ``necessary_squared_conjugator, ``two_mod_seven_obstruction,
      ``squared_conjugator_errors, ``squared_conjugator, ``eleven_power_corrections, ``eleven_dvd_inner,
      ``eleventh_power_corrections, ``eleven_dvd_inner_all, ``necessary_coprime_2310,
      ``thirteenth_power_corrections, ``thirteen_dvd_inner, ``necessary_coprime_30030,
      ``seventeenth_power_corrections, ``seventeen_dvd_inner, ``necessary_coprime_510510,
      ``cyclic_image_conjugator, ``placement_readings] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.OuterPowers
