import AK3LiftOppositePair

/-! Unrestricted exterior powers of A around the conjugate of an interior A-power. -/
namespace AK3.Lift.OuterPowers

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx dy)
open Power54 (M)

set_option maxRecDepth 24000

/-- s = 1 puts B on the left of the interior power; s = -1 puts its inverse there. -/
def middle (s i j l : ℤ) : F :=
  powerCandidate 6 * (dx^i * (dy^s * dx^j * (dy^s)⁻¹) * dx^l)

private theorem conjugated_left (g : F) (i j l : ℤ) :
    Block r f (powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)) := by
  let C := MiddleCorrections.corrections
  have ha : dx ∈ C := Subgroup.subset_normalClosure (Set.mem_insert ..)
  have mid := Subgroup.Normal.conj_mem (H := C) inferInstance _ (C.zpow_mem ha j) g
  exact MiddleCorrections.corrected_left 6 (C.mul_mem (C.mul_mem (C.zpow_mem ha i) mid) (C.zpow_mem ha l))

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

private theorem excludes {G : Type*} [Group G] (φ : F →* G) (s : ℤ) (a : Residues)
    (period : (φ dx)^a.period ∈ Subgroup.center G) (base : anchor φ s a ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e)) {i j l : ℤ}
    (hi : i % a.period = a.before) (hj : j % a.period = a.inside) (hl : l % a.period = a.after) :
    ¬ Block (middle s i j l) r e := by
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
  intro right
  exact apart (central_image_test ((block_iff_matches ..).mp (left_block s i j l))
    ((block_iff_matches ..).mp right) φ (fun w => (Subgroup.mem_center_iff.mp mid (φ w)).symm))

private def action {G : Type*} [Group G] (x y : G) : F →* G :=
  FreeGroup.lift fun i => if i = 0 then x else y

private def unit {p : ℕ} (x y : M p) (h : x*y = 1 := by decide +kernel)
    (h' : y*x = 1 := by decide +kernel) : (M p)ˣ := ⟨x,y,h,h'⟩

private inductive Probe where
  | matrices (p : ℕ) (x y : (M p)ˣ)
  | permutations (rPeriod : ℕ) (x y : Equiv.Perm (Fin 10))

private structure Test where
  residues : Residues
  probe : Probe

private abbrev Scalar {p : ℕ} (x : (M p)ˣ) := (x : M p) = Matrix.scalar (Fin 2) ((x : M p) 0 0)

private def Test.Valid (t : Test) (s : ℤ) : Prop := match t.probe with
  | .matrices _ x y =>
    let φ := action x y
    Scalar ((φ dx)^t.residues.period) ∧ Scalar (anchor φ s t.residues) ∧ (φ r).val.trace ≠ (φ e).val.trace
  | .permutations n x y =>
    let φ := action x y
    (φ dx)^t.residues.period = 1 ∧ anchor φ s t.residues = 1 ∧ (φ r)^n = 1 ∧ (φ e)^n ≠ 1

private instance (t : Test) (s : ℤ) : Decidable (t.Valid s) := by
  unfold Test.Valid
  split <;> infer_instance

private theorem Test.blocks (t : Test) (s : ℤ) (cert : t.Valid s) {i j l : ℤ}
    (hi : i % t.residues.period = t.residues.before) (hj : j % t.residues.period = t.residues.inside)
    (hl : l % t.residues.period = t.residues.after) : ¬ Block (middle s i j l) r e := by
  obtain ⟨a,v⟩ := t
  cases v with
  | matrices p x y =>
    obtain ⟨period,base,apart⟩ := cert
    exact excludes (action x y) s a (Power54.central_of_scalar period) (Power54.central_of_scalar base)
      (fun c => apart (Power48.trace_of_conjugate c)) hi hj hl
  | permutations n x y =>
    obtain ⟨period,base,rp,apart⟩ := cert
    have central {g : Equiv.Perm (Fin 10)} (h : g = 1) : g ∈ Subgroup.center _ :=
      h ▸ (Subgroup.center _).one_mem
    exact excludes (action x y) s a (central period) (central base)
      (fun c => apart (isConj_one_right.mp (rp ▸ c.pow n))) hi hj hl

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
  ⟨⟨4,3,1,2⟩, .permutations 6 ([0,1,5,3,6,4].formPerm) ([1,2,3,4,5,6,7].formPerm)⟩]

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
  ⟨⟨6,1,1,0⟩, .permutations 10 ([0,5,1,6,4,8,2,7,3,9].formPerm) ([2,3,4].formPerm * [5,6,7,8,9].formPerm)⟩]

set_option maxHeartbeats 8000000 in
private theorem backward_valid (v : Fin 12) : (backward v).Valid (-1) := by
  fin_cases v <;> decide +kernel

private theorem backward_covers : ∀ i l : Fin 6, ∃ v : Fin 12,
    (backward v).residues.covers 6 i.val 1 l.val := by decide +kernel

private def residue {n : ℕ} (pos : 0 < (n : ℤ)) (z : ℤ) : Fin n :=
  ⟨(z % n).toNat,by have := Int.emod_lt_of_pos z pos; omega⟩

private theorem residue_val {n : ℕ} (pos : 0 < (n : ℤ)) (z : ℤ) :
    ((residue pos z).val : ℤ) = z % n := Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt pos))

private theorem Test.blocks_of_cover {n a b c : ℕ} (t : Test) {s : ℤ} (valid : t.Valid s)
    (hit : t.residues.covers n a b c) {i j l : ℤ} (hi : (a : ℤ) = i % n)
    (hj : (b : ℤ) = j % n) (hl : (c : ℤ) = l % n) : ¬ Block (middle s i j l) r e := by
  obtain ⟨hd,h₁,h₂,h₃⟩ := hit
  have divides : (t.residues.period : ℤ) ∣ n := by exact_mod_cast hd
  have lift (z : ℤ) (x d : ℕ) (hx : (x : ℤ) = z % n) (h : x % t.residues.period = d) :
      z % t.residues.period = d := by
    have cast : (x : ℤ) % t.residues.period = d := by exact_mod_cast h
    rwa [hx,Int.emod_emod_of_dvd z divides] at cast
  exact t.blocks s valid (lift i _ _ hi h₁) (lift j _ _ hj h₂) (lift l _ _ hl h₃)

private theorem family {n size : ℕ} (hn : 0 < (n : ℤ)) (s : ℤ) (tests : Fin size → Test)
    (valid : ∀ v, (tests v).Valid s)
    (cover : ∀ i l : Fin n, ∃ v, (tests v).residues.covers n i.val 1 l.val)
    (i j l : ℤ) (hj : j % n = 1) : Block r f (middle s i j l) ∧ ¬ Block (middle s i j l) r e := by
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

private def parityAction : F →* (M 251)ˣ := action
  (unit !![0,249;1,94] !![47,1;125,0]) (unit !![216,229;0,43] !![43,22;0,216])

private theorem parity_readings :
    Scalar ((parityAction dx)^2) ∧ Scalar (parityAction (powerCandidate 6) * parityAction dx) ∧
    (parityAction r).val.trace ≠ (parityAction e).val.trace := by decide +kernel

/-- An even interior exponent disappears modulo the center, for every ambient conjugator. -/
theorem even_inner_odd_exterior (g : F) (i j l : ℤ) (hj : j % 2 = 0) (hs : (i+l) % 2 = 1) :
    let u := powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)
    Block r f u ∧ ¬ Block u r e := by
  dsimp only
  let φ := parityAction
  let q := QuotientGroup.mk' (Subgroup.center (M 251)ˣ)
  let ψ := q.comp φ
  obtain ⟨square,base,apart⟩ := parity_readings
  have p : (ψ dx)^2 = 1 := by
    change (q (φ dx))^2 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Power54.central_of_scalar square)
  have ref : ψ (powerCandidate 6) * ψ dx = 1 := by
    change q (φ (powerCandidate 6)) * q (φ dx) = 1
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Power54.central_of_scalar base)
  have shut : (ψ dx)^j = 1 := by
    rw [zpow_eq_zpow_emod' j p]
    change (ψ dx)^(j % 2) = 1
    rw [hj,zpow_zero]
  have sum : (ψ dx)^(i+l) = ψ dx := by
    rw [zpow_eq_zpow_emod' (i+l) p]
    change (ψ dx)^((i+l) % 2) = ψ dx
    rw [hs,zpow_one]
  have mid : φ (powerCandidate 6 * (dx^i * (g * dx^j * g⁻¹) * dx^l)) ∈ Subgroup.center _ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ _ = 1
    simp only [map_mul,map_zpow,map_inv,shut,mul_one,mul_inv_cancel]
    rw [← zpow_add,sum]
    exact ref
  refine ⟨conjugated_left g i j l,fun right => ?_⟩
  exact apart (Power48.trace_of_conjugate (central_image_test ((block_iff_matches ..).mp
    (conjugated_left g i j l)) ((block_iff_matches ..).mp right) φ
    (fun w => (Subgroup.mem_center_iff.mp mid (φ w)).symm)))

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
      ``necessary_outer_residues, ``even_inner_odd_exterior, ``necessary_at_four, ``placement_readings] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.OuterPowers
