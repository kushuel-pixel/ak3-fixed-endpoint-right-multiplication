import AK3LiftYConjugator

/-! A fixed quotient for the remaining cubic class of the y conjugator. -/
namespace AK3.Lift.CubicTarget

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open AK3.SSeven.Endpoint (ey yExp ey_mul ey_inv ey_r)
open SingleCorrection (dx)
open CubicCover (correction)

abbrev v : F := correction Y 0 2 1
abbrev middle : F := powerCandidate 6 * v
abbrev cube : F := dx^(3 : ℕ)

/-- The fixed middle is killed, and the cube commutes with the two free generators. -/
def relators : Set F := {middle, ⁅cube,X⁆, ⁅cube,Y⁆}
abbrev Q := F ⧸ Subgroup.normalClosure relators
def project : F →* Q := QuotientGroup.mk' _

private theorem kills {w : F} (hw : w ∈ relators) : project w = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hw)

private theorem commutes_words {G : Type*} [Group G] (φ : F →* G) {z : G}
    (hx : Commute z (φ X)) (hy : Commute z (φ Y)) (w : F) : Commute z (φ w) := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_right _
  | of i => fin_cases i <;> first | exact hx | exact hy
  | inv_of i h => rw [map_inv]; exact h.inv_right
  | mul u w hu hw => rw [map_mul]; exact hu.mul_right hw

theorem quotient_readings : project middle = 1 ∧ project cube ∈ Subgroup.center Q := by
  refine ⟨kills (by simp [relators]),Subgroup.mem_center_iff.mpr ?_⟩
  intro z
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure relators) z
  apply (commutes_words project _ _ w).eq.symm
  · apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact kills (by simp [relators])
  · apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact kills (by simp [relators])

/-- One nonconjugacy proof in Q would exclude every insertion in the remaining class. -/
theorem excludes_class (apart : ¬ IsConj (project r) (project e)) {c : F}
    (same : rowProjection cube c = rowProjection cube v) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  apply CubicCover.of_central_action project 6 (CubicCover.correction_mem Y 0 2 1)
    (by simpa only [cube,map_pow] using quotient_readings.2) _ apart same
  rw [show powerCandidate 6 * correction Y 0 2 1 = middle from rfl,quotient_readings.1]
  exact Subgroup.one_mem _

theorem necessary_for_lift {c : F} (same : rowProjection cube c = rowProjection cube v)
    (right : Block (powerCandidate 6 * c) r e) : IsConj (project r) (project e) := by
  by_contra apart
  exact (excludes_class apart same).2 right

/-- The same conjugating word from an actual second block must conjugate the endpoints in Q. -/
theorem witness_in_quotient {c g : F} (same : rowProjection cube c = rowProjection cube v)
    (h : rowProjection (powerCandidate 6*c) (g*r*g⁻¹) = rowProjection (powerCandidate 6*c) e) :
    project (g*r*g⁻¹) = project e := by
  have compare {G : Type} [Group G] (φ : F →* G) (k : φ cube = 1) : φ c = φ v :=
    congrArg (QuotientGroup.lift _ φ (Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.mpr k) : rowNormal cube ≤ φ.ker)) same
  let q := QuotientGroup.mk' (Subgroup.center Q)
  let φ := q.comp project
  have pass := compare φ ((QuotientGroup.eq_one_iff _).mpr quotient_readings.2)
  let u := powerCandidate 6 * c
  have central : project u ∈ Subgroup.center Q := by
    apply (QuotientGroup.eq_one_iff _).mp
    change φ (powerCandidate 6*c) = 1
    rw [map_mul,pass,← map_mul]
    change q (project middle) = 1
    rw [quotient_readings.1,map_one]
  have degree : ey c = ey v := congrArg Multiplicative.toAdd (compare yExp (by decide +kernel))
  have hu : ey u = -1 := by
    change ey (powerCandidate 6*c) = -1
    rw [ey_mul,degree]
    decide +kernel
  let ψ := heightCorrection project u (fun w => (Subgroup.mem_center_iff.mp central (project w)).symm)
  have killed : ψ u = 1 := by
    change project u * (project u)^(-(ey u)*ey u) = 1
    rw [hu]; simp
  have keep (w : F) (hw : ey w = 0) : ψ w = project w := by
    change project w * (project u)^(-(ey u)*ey w) = project w
    rw [hw,mul_zero,zpow_zero,mul_one]
  let lift := QuotientGroup.lift _ ψ (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr killed) : rowNormal u ≤ ψ.ker)
  have eq : ψ (g*r*g⁻¹) = ψ e := congrArg lift h
  rw [keep _ (by simp only [ey_mul,ey_inv,ey_r]; omega),keep e (by decide +kernel)] at eq
  exact eq

/-- Any action centralizing the two words on the image of F gives the same
endpoint readings as a homomorphism out of Q. -/
theorem factor_endpoints {G : Type*} [Group G] (φ : F →* G)
    (ax : Commute (φ cube) (φ X)) (ay : Commute (φ cube) (φ Y))
    (ux : Commute (φ middle) (φ X)) (uy : Commute (φ middle) (φ Y)) :
    ∃ h : Q →* G, h (project r) = φ r ∧ h (project e) = φ e := by
  let ψ := heightCorrection φ middle (commutes_words φ ux uy)
  have ht : ey middle = -1 := by decide +kernel
  have kept (w : F) (hw : ey w = 0) : ψ w = φ w := by
    change φ w * (φ middle)^(-(ey middle)*ey w) = φ w
    rw [hw,mul_zero,zpow_zero,mul_one]
  have base : ψ middle = 1 := by
    change φ middle * (φ middle)^(-(ey middle)*ey middle) = 1
    rw [ht]; simp
  have ker : Subgroup.normalClosure relators ≤ ψ.ker := by
    apply Subgroup.normalClosure_le_normal
    intro w hw
    change ψ w = 1
    rcases (show w = middle ∨ w = ⁅cube,X⁆ ∨ w = ⁅cube,Y⁆ by simpa [relators] using hw) with h|h|h
    · exact h ▸ base
    · rw [h,kept _ (by decide +kernel),map_commutatorElement,ax.commutator_eq]
    · rw [h,kept _ (by decide +kernel),map_commutatorElement,ay.commutator_eq]
  exact ⟨QuotientGroup.lift _ ψ ker,kept r (by decide +kernel),kept e (by decide +kernel)⟩

/-- Conjugacy in Q is equivalent to conjugacy in every such central test;
the implication from an actual second block is given by necessary_for_lift. -/
theorem conjugate_iff_all_images : IsConj (project r) (project e) ↔
    ∀ (G : Type) [Group G] (φ : F →* G),
      Commute (φ cube) (φ X) → Commute (φ cube) (φ Y) →
      Commute (φ middle) (φ X) → Commute (φ middle) (φ Y) → IsConj (φ r) (φ e) := by
  constructor
  · intro conj G inst φ ax ay ux uy
    obtain ⟨h,hr,he⟩ := factor_endpoints φ ax ay ux uy
    simpa only [hr,he] using h.map_isConj conj
  · intro all
    have central (w : F) : Commute (project cube) (project w) :=
      (Subgroup.mem_center_iff.mp quotient_readings.2 _).symm
    exact all Q project (central X) (central Y)
      (quotient_readings.1 ▸ Commute.one_left _) (quotient_readings.1 ▸ Commute.one_left _)

/-- A positive letter denotes a conjugate of A³. The order is read in the free group. -/
def pair (reverse : Bool) : F :=
  if reverse then correction X 0 3 0 * correction Y 0 3 0 else YConjugator.mixedPair

private theorem pair_mem (reverse : Bool) : pair reverse ∈ rowNormal dx := by
  cases reverse <;> exact (rowNormal dx).mul_mem (CubicCover.correction_mem _ _ _ _)
    (CubicCover.correction_mem _ _ _ _)

/-- Passing to this quotient allows arbitrary insertions of conjugates of both relators. -/
def pairErrors (m : ℕ) (reverse : Bool) : Subgroup F :=
  Subgroup.normalClosure {dx^m, (pair reverse)^60}

instance (m : ℕ) (reverse : Bool) : (pairErrors m reverse).Normal := Subgroup.normalClosure_normal

private def readPair (m : ℕ) (rev : Bool) := QuotientGroup.mk' (pairErrors m rev)

private theorem lift_pair_reading {G : Type*} [Group G] (φ : F →* G) {m : ℕ} {rev : Bool}
    (ha : φ (dx^m) = 1) (hp : φ ((pair rev)^60) = 1) {s t : F}
    (same : readPair m rev s = readPair m rev t) : φ s = φ t := by
  have ker : pairErrors m rev ≤ φ.ker := Subgroup.normalClosure_le_normal
    (Set.insert_subset ha (Set.singleton_subset_iff.mpr hp))
  exact congrArg (QuotientGroup.lift _ φ ker) same

private theorem central_power {G : Type*} [Group G] {a : G} {k m : ℕ}
    (ha : a^k ∈ Subgroup.center G) (dvd : k ∣ m) : a^m ∈ Subgroup.center G := by
  obtain ⟨j,rfl⟩ := dvd
  rw [pow_mul]
  exact (Subgroup.center G).pow_mem ha j

private theorem pair_test {G : Type*} [Group G] (φ : F →* G) (rev : Bool)
    {m a b k : ℕ} (ac : (φ dx)^a ∈ Subgroup.center G) (am : a ∣ m)
    (per : (φ (pair rev))^k ∈ Subgroup.center G) (period : k ∣ 60)
    (base : φ middle * (φ (pair rev))^b ∈ Subgroup.center G) (apart : ¬ IsConj (φ r) (φ e))
    {n : ℤ} (hit : n%k = b) {c : F}
    (same : readPair m rev c = readPair m rev (v * (pair rev)^n)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  have ha : dx ∈ rowNormal dx := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have q1 {w : F} (h : w ∈ rowNormal dx) : rowProjection dx w = 1 :=
    (QuotientGroup.eq_one_iff _).mpr h
  have hread := lift_pair_reading (rowProjection dx) (q1 ((rowNormal dx).pow_mem ha m))
    (q1 ((rowNormal dx).pow_mem (pair_mem rev) 60)) same
  have hc : c ∈ rowNormal dx := (QuotientGroup.eq_one_iff _).mp (hread.trans (q1
    ((rowNormal dx).mul_mem (CubicCover.correction_mem Y 0 2 1) ((rowNormal dx).zpow_mem (pair_mem rev) n))))
  have left := (AnchorWords.arbitrary_correction 6 hc).1
  let q := QuotientGroup.mk' (Subgroup.center G)
  let ψ := q.comp φ
  have killed {w : F} (h : φ w ∈ Subgroup.center G) : ψ w = 1 := (QuotientGroup.eq_one_iff _).mpr h
  have read := lift_pair_reading ψ (killed (by simpa only [map_pow] using central_power ac am))
    (killed (by simpa only [map_pow] using central_power per period)) same
  have mid : φ (powerCandidate 6 * c) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ (powerCandidate 6 * c) = 1
    rw [map_mul,read,← map_mul,← mul_assoc]
    apply killed
    rw [map_mul,map_zpow]
    exact Power54.central_mul_zpow_at_residue base per hit
  exact ⟨left,fun right => apart (central_image_test ((block_iff_matches ..).mp left)
    ((block_iff_matches ..).mp right) φ (fun w => (Subgroup.mem_center_iff.mp mid (φ w)).symm))⟩

private def action {G : Type*} [Group G] (x y : G) : F →* G :=
  FreeGroup.lift fun i => if i = 0 then x else y

private def unit {p : ℕ} (x y : Power54.M p) (xy : x*y = 1 := by decide +kernel)
    (yx : y*x = 1 := by decide +kernel) : (Power54.M p)ˣ := ⟨x,y,xy,yx⟩

private inductive Probe where
  | matrix (p : ℕ) (x y : (Power54.M p)ˣ)
  | perm (degree exponent : ℕ) (x y : Equiv.Perm (Fin degree)) (rKilled : Bool)

private structure Row where
  reverse : Bool
  residue : ℕ
  period : ℕ
  aPeriod : ℕ
  probe : Probe

private abbrev Scalar {p : ℕ} (M : (Power54.M p)ˣ) := M.val = Matrix.scalar (Fin 2) (M.val 0 0)

private def Row.Valid (t : Row) : Prop := match t.probe with
  | .matrix _ x y =>
    let φ := action x y
    Scalar ((φ dx)^t.aPeriod) ∧ Scalar ((φ (pair t.reverse))^t.period) ∧
      Scalar (φ middle * (φ (pair t.reverse))^t.residue) ∧ (φ r).val.trace ≠ (φ e).val.trace
  | .perm _ h x y rKilled =>
    let φ := action x y
    (φ dx)^t.aPeriod = 1 ∧ (φ (pair t.reverse))^t.period = 1 ∧
      φ middle * (φ (pair t.reverse))^t.residue = 1 ∧
      (if rKilled then (φ r)^h = 1 ∧ (φ e)^h ≠ 1 else (φ e)^h = 1 ∧ (φ r)^h ≠ 1)

private instance (t : Row) : Decidable t.Valid := by
  unfold Row.Valid
  split <;> infer_instance

private def Row.Covers (t : Row) (m : ℕ) (rev : Bool) (s : Fin 60) : Prop :=
  t.reverse = rev ∧ t.aPeriod ∣ m ∧ t.period ∣ 60 ∧ s.val % t.period = t.residue

private instance (t : Row) (m : ℕ) (rev : Bool) (s : Fin 60) : Decidable (t.Covers m rev s) := by
  unfold Row.Covers
  infer_instance

private theorem Row.blocks (t : Row) (cert : t.Valid) {m : ℕ} {rev : Bool} {n : ℤ}
    {s : Fin 60} (hs : (s.val : ℤ) = n%60) (cover : t.Covers m rev s) {c : F}
    (same : readPair m rev c = readPair m rev (v * (pair rev)^n)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  obtain ⟨rfl,am,dvd,mod⟩ := cover
  have hit : n % (t.period : ℤ) = t.residue := by
    have h : (t.period : ℤ) ∣ 60 := by exact_mod_cast dvd
    rw [← Int.emod_emod_of_dvd n h,← hs]
    exact_mod_cast mod
  obtain ⟨rev,b,k,a,p⟩ := t
  cases p with
  | matrix p x y =>
    obtain ⟨ac,per,base,hre⟩ := cert
    exact pair_test (action x y) rev (Power54.central_of_scalar ac) am (Power54.central_of_scalar per) dvd
      (Power54.central_of_scalar base) (fun h => hre (Power48.trace_of_conjugate h)) hit same
  | perm d e0 x y rKilled =>
    obtain ⟨ac,per,base,hre⟩ := cert
    apply pair_test (action x y) rev (ac ▸ (Subgroup.center _).one_mem) am
      (per ▸ (Subgroup.center _).one_mem) dvd (base ▸ (Subgroup.center _).one_mem) _ hit same
    intro h
    cases rKilled with
    | false => exact hre.2 (isConj_one_right.mp (hre.1 ▸ h.symm.pow e0))
    | true => exact hre.2 (isConj_one_right.mp (hre.1 ▸ h.pow e0))

private def tabulated {n : ℕ} (forward backward : Fin n → Fin n)
    (left : ∀ i, backward (forward i) = i := by decide +kernel)
    (right : ∀ i, forward (backward i) = i := by decide +kernel) : Equiv.Perm (Fin n) :=
  ⟨forward,backward,left,right⟩

private def rows : Fin 13 → Row := ![
  ⟨false,0,4,6,.matrix 47 (unit !![0,46;1,10] !![10,1;46,0]) (unit !![26,36;1,43] !![43,11;46,26])⟩,
  ⟨false,1,2,15,.matrix 59 (unit !![0,58;1,1] !![1,1;58,0]) (unit !![41,56;1,46] !![46,3;58,41])⟩,
  ⟨false,2,4,5,.perm 12 10
      ([0,3,2,6,8,5].formPerm * [1,4,7,9,10,11].formPerm) ([0,1,2].formPerm * [3,4,5].formPerm) true⟩,
  ⟨true,0,4,6,.matrix 47 (unit !![0,46;1,10] !![10,1;46,0]) (unit !![26,36;1,43] !![43,11;46,26])⟩,
  ⟨true,1,3,5,.perm 10 2
      ([0,2,8,6,1,3,5,9,7,4].formPerm) ([0,1,2,3,4,5].formPerm * [6,7].formPerm) true⟩,
  ⟨true,1,10,5,.matrix 19 (unit !![0,18;1,6] !![6,1;18,0]) (unit !![2,18;1,0] !![0,1;18,2])⟩,
  ⟨true,2,4,5,.perm 7 4
      ([0,1,3].formPerm * [2,5,4,6].formPerm) ([0,1,2].formPerm * [3,4,5].formPerm) true⟩,
  ⟨true,2,15,15,.matrix 31 (unit !![0,28;1,1] !![21,1;10,0]) (unit !![2,24;4,2] !![2,7;27,2])⟩,
  ⟨true,3,4,6,.perm 11 6
      ([0,2,8].formPerm * [1,5,3,10,7,6].formPerm * [4,9].formPerm) ([0,1,2,3,4,5,6,7,8,9,10].formPerm) true⟩,
  ⟨true,3,5,5,.matrix 31 (unit !![0,28;1,4] !![22,1;10,0]) (unit !![2,16;3,9] !![9,15;28,2])⟩,
  ⟨true,4,5,5,.perm 8 15
      ([2,6,5,3].formPerm * [4,7].formPerm) ([0,1,2,3,4,5,6].formPerm) true⟩,
  ⟨true,5,20,6,.matrix 479 (unit !![0,466;1,132] !![47,1;221,0]) (unit !![387,146;2,304] !![304,333;477,387])⟩,
  ⟨true,12,15,15,.perm 17 5
      (tabulated ![15,2,12,5,10,4,3,8,16,1,9,14,13,11,7,6,0] ![16,9,1,6,5,3,15,14,7,10,4,13,2,12,11,0,8]) (tabulated ![6,9,4,15,16,11,12,8,2,10,14,7,3,5,13,1,0] ![16,15,8,12,2,13,0,11,7,1,9,5,6,14,10,3,4]) true⟩]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem all_valid (i : Fin 13) : (rows i).Valid := by
  fin_cases i <;> decide +kernel

private theorem covers : ∀ (rev : Bool) (s : Fin 60), ∃ i, (rows i).Covers 30 rev s := by
  decide +kernel

/-- Both orders, all integer powers, and arbitrary insertions of conjugates of A³⁰
and of the sixtieth power of the chosen pair. -/
theorem all_pair_powers (rev : Bool) (n : ℤ) {c : F}
    (same : QuotientGroup.mk' (pairErrors 30 rev) c =
      QuotientGroup.mk' (pairErrors 30 rev) (v * (pair rev)^n)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  let s : Fin 60 := ⟨(n%60).toNat,by omega⟩
  obtain ⟨i,hit⟩ := covers rev s
  exact (rows i).blocks (all_valid i) (Int.toNat_of_nonneg (by omega)) hit same

/-- The two pair powers are conjugate, so both tests use the same normal subgroup. -/
theorem pairErrors_eq (m : ℕ) (rev : Bool) : pairErrors m rev = pairErrors m false := by
  cases rev with
  | false => rfl
  | true =>
    let b := correction Y 0 3 0
    have swap : pair true = b⁻¹ * pair false * b := by
      simp [pair,b,YConjugator.mixedPair]
    have back : pair false = b * pair true * b⁻¹ := by rw [swap]; group
    have le (u w : F) (z : F) (hz : u = z * w * z⁻¹) :
        Subgroup.normalClosure ({dx^m,u^60} : Set F) ≤ Subgroup.normalClosure ({dx^m,w^60} : Set F) := by
      let N := Subgroup.normalClosure ({dx^m,w^60} : Set F)
      have hw : w^60 ∈ N := Subgroup.subset_normalClosure (by simp)
      apply Subgroup.normalClosure_le_normal
      refine Set.insert_subset (Subgroup.subset_normalClosure (Set.mem_insert ..)) (Set.singleton_subset_iff.mpr ?_)
      rw [hz,conj_pow]
      exact Subgroup.Normal.conj_mem (H := N) inferInstance _ hw z
    exact le_antisymm (le _ _ b⁻¹ (by simpa using swap)) (le _ _ b back)

/-- A successful correction must avoid two cyclic subgroups in one fixed quotient. -/
theorem avoids_pair_powers {c : F} (right : Block (powerCandidate 6 * c) r e) (rev : Bool) :
    let π := QuotientGroup.mk' (pairErrors 30 false)
    π (v⁻¹*c) ∉ Subgroup.zpowers (π (pair rev)) := by
  let π := QuotientGroup.mk' (pairErrors 30 false)
  change π (v⁻¹*c) ∉ Subgroup.zpowers (π (pair rev))
  intro member
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp member
  have eq : π c = π (v * (pair rev)^n) := by
    rw [map_mul,map_zpow,hn,map_mul,map_inv,mul_inv_cancel_left]
  let q := QuotientGroup.mk' (pairErrors 30 rev)
  have sub : pairErrors 30 false ≤ q.ker := fun w hw =>
    (QuotientGroup.eq_one_iff _).mpr ((pairErrors_eq 30 rev).ge hw)
  exact (all_pair_powers rev n (congrArg (QuotientGroup.lift _ q sub) eq)).2 right

/-- In affine coordinates these matrices send t to 226t and 225t+1 modulo 341. -/
def at341 := action (unit (p := 341) !![226,0;0,1] !![255,0;0,1])
    (unit !![225,1;0,1] !![97,244;0,1])

private theorem affine_readings :
    at341 dx = 1 ∧ at341 (powerCandidate 6) = 1 ∧
    (at341 r).val = !![226,0;0,1] ∧ (at341 e).val = !![226,115;0,1] := by decide +kernel

def offset (g : F) : ZMod 341 := (at341 g).val 0 1

private theorem bottom_row (g : F) : (at341 g).val 1 0 = 0 ∧ (at341 g).val 1 1 = 1 := by
  induction g using FreeGroup.induction_on with
  | one => decide +kernel
  | of i => fin_cases i <;> decide +kernel
  | inv_of i _ => fin_cases i <;> decide +kernel
  | mul u v hu hv =>
    simp [map_mul,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,hu.1,hu.2,hv.1,hv.2]

/-- Exactly the conjugators sending zero to 98 pass this finite endpoint test. -/
theorem affine_conjugator_iff (g : F) : at341 (g*r*g⁻¹) = at341 e ↔ offset g = 98 := by
  obtain ⟨_,_,hr,he⟩ := affine_readings
  obtain ⟨h0,h1⟩ := bottom_row g
  have sole : ∀ t : ZMod 341, t = 226*t+115 ↔ t = 98 := by decide +kernel
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul,← Units.val_inj,Units.val_mul,Units.val_mul,hr,he]
  constructor
  · intro h
    apply (sole _).mp
    simpa [offset,Matrix.mul_apply,Fin.sum_univ_two,h1] using congrArg (fun m : Power54.M 341 => m 0 1) h
  · intro h
    change (at341 g).val 0 1 = 98 at h
    have eq := (sole _).mpr h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h0,h1,mul_comm] at eq ⊢
    exact eq

private theorem kills_correction {c : F} (hc : c ∈ rowNormal dx) :
    at341 (powerCandidate 6 * c) = 1 := by
  have ker : rowNormal dx ≤ at341.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr affine_readings.1)
  rw [map_mul,affine_readings.2.1,MonoidHom.mem_ker.mp (ker hc),mul_one]

/-- A conjugating word for any actual second block with an A-correction must pass the test. -/
theorem necessary_offset {c : F} (hc : c ∈ rowNormal dx) {g : F}
    (witness : rowProjection (powerCandidate 6 * c) (g*r*g⁻¹) =
      rowProjection (powerCandidate 6 * c) e) : offset g = 98 := by
  let h := QuotientGroup.lift _ at341 (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (kills_correction hc)) : rowNormal (powerCandidate 6*c) ≤ at341.ker)
  exact (affine_conjugator_iff g).mp (congrArg h witness)

/-- The affine obstruction is attained by this word; its reading alone does not decide a block. -/
theorem affine_example : offset (⁅X,Y⁆^(-42 : ℤ)) = 98 := by decide +kernel

private def affineQuotient : Q →* (Power54.M 341)ˣ :=
  QuotientGroup.lift _ at341 (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · exact kills_correction (CubicCover.correction_mem Y 0 2 1)
    · change at341 ⁅cube,X⁆ = 1
      simp [cube,map_commutatorElement,affine_readings.1]
    · change at341 ⁅cube,Y⁆ = 1
      simp [cube,map_commutatorElement,affine_readings.1]))

private theorem affineQuotient_project (w : F) : affineQuotient (project w) = at341 w := rfl

theorem quotient_endpoints_ne : project r ≠ project e := by
  intro h
  have eq := congrArg (fun z : Q => (affineQuotient z).val 0 1) h
  simp only [affineQuotient_project,affine_readings.2.2.1,affine_readings.2.2.2] at eq
  exact (by decide : (0 : ZMod 341) ≠ 115) eq

theorem quotient_conjugator_offset {g : F} (h : project (g*r*g⁻¹) = project e) : offset g = 98 := by
  apply (affine_conjugator_iff g).mp
  simpa only [affineQuotient_project] using congrArg affineQuotient h

open Lean in
run_cmd do
  for n in [``quotient_readings,``excludes_class,``necessary_for_lift,``witness_in_quotient,``factor_endpoints,
      ``conjugate_iff_all_images,``all_pair_powers,``pairErrors_eq,``avoids_pair_powers,
      ``affine_conjugator_iff,``necessary_offset,``affine_example,``quotient_endpoints_ne,
      ``quotient_conjugator_offset] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicTarget
