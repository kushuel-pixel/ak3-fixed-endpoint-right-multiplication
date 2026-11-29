import AK3LiftMiddleCorrections

/-! At k = 6 modulo 60 every integer power of [x,r] fails on the right. -/
namespace AK3.Lift.SingleCorrection

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open Power54 (M)

set_option maxRecDepth 24000

abbrev dx := ⁅X,r⁆
abbrev dy := ⁅Y,r⁆

/-- Errors that all seven certificates kill after quotienting their targets by the center. -/
abbrev errors := Subgroup.normalClosure ({dx^9, dy^270} : Set F)

private theorem errors_le_of {H : Subgroup F} [H.Normal] (hx : dx^9 ∈ H) (hy : dy^270 ∈ H) :
    errors ≤ H :=
  Subgroup.normalClosure_le_normal (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))

private theorem errors_le : errors ≤ MiddleCorrections.corrections :=
  errors_le_of (MiddleCorrections.corrections.pow_mem (Subgroup.subset_normalClosure (Set.mem_insert ..)) 9)
    (MiddleCorrections.corrections.pow_mem
      (Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) 270)

private theorem power_mem {G : Type*} [Group G] (H : Subgroup G) {g : G} {m n : ℕ}
    (hm : g^m ∈ H) (dvd : m ∣ n) : g^n ∈ H := by
  obtain ⟨t,rfl⟩ := dvd
  rw [pow_mul]
  exact H.pow_mem hm t

private theorem left_block (k j : ℤ) {t : F} (ht : t ∈ errors) :
    Block r f (powerCandidate k * (dx^j * t)) :=
  MiddleCorrections.corrected_left k (MiddleCorrections.corrections.mul_mem
    (MiddleCorrections.corrections.zpow_mem (Subgroup.subset_normalClosure (Set.mem_insert ..)) j)
    (errors_le ht))

/-- Reducing k and j in the quotient by the center suffices. The separation
of r from e is read in the original group by the central-image test. -/
private theorem excludes {G : Type*} [Group G] (φ : F →* G) (m a : ℕ)
    (rPeriod : (φ r)^60 ∈ Subgroup.center G) (xPeriod : (φ dx)^m ∈ Subgroup.center G)
    (base : φ (powerCandidate 6) * (φ dx)^a ∈ Subgroup.center G)
    (hiddenX : (φ dx)^9 ∈ Subgroup.center G) (hiddenY : (φ dy)^270 ∈ Subgroup.center G)
    (apart : ¬ IsConj (φ r) (φ e))
    {k j : ℤ} (hk : k % 60 = 6) (hj : j % (m : ℤ) = a) {t : F} (ht : t ∈ errors) :
    ¬ Block (powerCandidate k * (dx^j * t)) r e := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let ψ := q.comp φ
  have pow_one (w : F) (n : ℕ) (hn : (φ w)^n ∈ Subgroup.center G) : (ψ w)^n = 1 := by
    change (q (φ w))^n = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hn
  have ker : errors ≤ ψ.ker := by
    apply errors_le_of
    · exact MonoidHom.mem_ker.mpr (by rw [map_pow]; exact pow_one dx 9 hiddenX)
    · exact MonoidHom.mem_ker.mpr (by rw [map_pow]; exact pow_one dy 270 hiddenY)
  have anchor : ψ (powerCandidate 6) * (ψ dx)^a = 1 := by
    change q (φ (powerCandidate 6)) * (q (φ dx))^a = 1
    rw [← map_pow, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr base
  have mid : φ (powerCandidate k * (dx^j * t)) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ (powerCandidate k * (dx^j * t)) = 1
    simp only [powerCandidate, map_mul, map_zpow, show ψ t = 1 from ker ht, mul_one]
    rw [zpow_eq_zpow_emod' k (pow_one r 60 rPeriod),
      zpow_eq_zpow_emod' j (pow_one dx m xPeriod)]
    change ψ f * (ψ r)^(k % 60) * (ψ dx)^(j % (m : ℤ)) = 1
    rw [hk,hj,zpow_natCast]
    simpa only [powerCandidate, map_mul, map_zpow] using anchor
  intro path
  exact apart (central_image_test ((block_iff_matches ..).mp (left_block k j ht))
    ((block_iff_matches ..).mp path) φ (fun w => (Subgroup.mem_center_iff.mp mid (φ w)).symm))

private structure MatrixTest where
  p : ℕ
  period : ℕ
  residue : ℕ
  rPeriod : ℕ
  yPeriod : ℕ
  x : (M p)ˣ
  y : (M p)ˣ

private def MatrixTest.action (s : MatrixTest) : F →* (M s.p)ˣ :=
  FreeGroup.lift fun i => if i = 0 then s.x else s.y

private abbrev Scalar {p : ℕ} (v : (M p)ˣ) :=
  (v : M p) = Matrix.scalar (Fin 2) ((v : M p) 0 0)

private def MatrixTest.Valid (s : MatrixTest) : Prop :=
  let φ := s.action
  s.rPeriod ∣ 60 ∧ s.period ∣ 9 ∧ s.yPeriod ∣ 270 ∧
    Scalar ((φ r)^s.rPeriod) ∧ Scalar ((φ dx)^s.period) ∧
    Scalar (φ (powerCandidate 6) * (φ dx)^s.residue) ∧
    Scalar ((φ dy)^s.yPeriod) ∧ (φ r : M s.p).trace ≠ (φ e : M s.p).trace

private instance (s : MatrixTest) : Decidable s.Valid := by unfold MatrixTest.Valid; infer_instance

private def matrix : Fin 6 → MatrixTest := ![
  ⟨19, 9, 0, 20, 9,
    ⟨!![0,17;1,9], !![14,1;9,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![18,0;4,18], !![18,0;15,18], by decide +kernel, by decide +kernel⟩⟩,
  ⟨53, 3, 1, 4, 27,
    ⟨!![0,51;1,19], !![36,1;26,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![14,17;28,0], !![0,36;25,14], by decide +kernel, by decide +kernel⟩⟩,
  ⟨19, 9, 2, 2, 10,
    ⟨!![0,18;1,6], !![6,1;18,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![6,2;9,0], !![0,17;10,6], by decide +kernel, by decide +kernel⟩⟩,
  ⟨19, 9, 3, 2, 10,
    ⟨!![0,17;1,1], !![10,1;9,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![4,0;5,5], !![5,0;14,4], by decide +kernel, by decide +kernel⟩⟩,
  ⟨19, 9, 5, 10, 5,
    ⟨!![0,18;1,5], !![5,1;18,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![2,6;0,10], !![10,13;0,2], by decide +kernel, by decide +kernel⟩⟩,
  ⟨19, 9, 8, 6, 5,
    ⟨!![0,17;1,2], !![1,1;9,0], by decide +kernel, by decide +kernel⟩,
    ⟨!![4,5;0,5], !![5,14;0,4], by decide +kernel, by decide +kernel⟩⟩]

set_option maxHeartbeats 8000000 in
private theorem matrix_valid (i : Fin 6) : (matrix i).Valid := by
  fin_cases i <;> decide +kernel

/-- The one remaining residue uses ordinary permutations on ten points. -/
private def perm : F →* Equiv.Perm (Fin 10) := FreeGroup.lift fun i =>
  if i = 0 then [0,1,4].formPerm * [2,7,8,3,9,5].formPerm
  else [1,2,3].formPerm * [4,5,6].formPerm * [7,8,9].formPerm

private theorem perm_excludes {k j : ℤ} (hk : k % 60 = 6) (hj : j % 9 = 6)
    {t : F} (ht : t ∈ errors) : ¬ Block (powerCandidate k * (dx^j * t)) r e := by
  have cert : (perm r)^6 = 1 ∧ (perm e)^6 ≠ 1 ∧ (perm dx)^9 = 1 ∧
      perm (powerCandidate 6) * (perm dx)^6 = 1 ∧ (perm dy)^9 = 1 := by decide +kernel
  obtain ⟨hr,he,xp,base,yp⟩ := cert
  have central {g : Equiv.Perm (Fin 10)} (h : g = 1) : g ∈ Subgroup.center _ :=
    h ▸ (Subgroup.center _).one_mem
  have apart (h : IsConj (perm r) (perm e)) : False :=
    he (isConj_one_right.mp (hr ▸ h.pow 6))
  exact excludes perm 9 6 (power_mem _ (central hr) (by decide : 6 ∣ 60)) (central xp)
    (central base) (central xp) (power_mem _ (central yp) (by decide : 9 ∣ 270)) apart hk hj ht

private theorem matrix_excludes (i : Fin 6) {k j : ℤ} (hk : k % 60 = 6)
    (hj : j % ((matrix i).period : ℤ) = (matrix i).residue) {t : F} (ht : t ∈ errors) :
    ¬ Block (powerCandidate k * (dx^j * t)) r e := by
  obtain ⟨dr,dx9,dy270,rp,xp,base,yp,traces⟩ := matrix_valid i
  exact excludes (matrix i).action _ _ (power_mem _ (Power54.central_of_scalar rp) dr)
    (Power54.central_of_scalar xp) (Power54.central_of_scalar base)
    (power_mem _ (Power54.central_of_scalar xp) dx9) (power_mem _ (Power54.central_of_scalar yp) dy270)
    (fun conj => traces (Power48.trace_of_conjugate conj)) hk hj ht

/-- At k = 6 modulo 60 the left block exists, but no right block can use a
correction that is a power of [x,r] modulo the stated normal closure. -/
theorem all_powers_with_errors {k : ℤ} (hk : k % 60 = 6) (j : ℤ) {t : F} (ht : t ∈ errors) :
    Block r f (powerCandidate k * (dx^j * t)) ∧ ¬ Block (powerCandidate k * (dx^j * t)) r e := by
  refine ⟨left_block k j ht,?_⟩
  have cases : ∀ a : Fin 9, a.val = 6 ∨ ∃ i : Fin 6,
      (a.val : ℤ) % ((matrix i).period : ℤ) = (matrix i).residue ∧ ((matrix i).period : ℤ) ∣ 9 := by
    decide +kernel
  let a : Fin 9 := ⟨(j%9).toNat,by omega⟩
  have ha : (a.val : ℤ) = j%9 := by dsimp [a]; omega
  rcases cases a with h | ⟨i,h,divides⟩
  · exact perm_excludes hk (by omega) ht
  · rw [ha,Int.emod_emod_of_dvd j divides] at h
    exact matrix_excludes i hk h ht

theorem all_powers {k : ℤ} (hk : k % 60 = 6) (j : ℤ) :
    Block r f (powerCandidate k * dx^j) ∧ ¬ Block (powerCandidate k * dx^j) r e := by
  simpa only [mul_one] using all_powers_with_errors hk j errors.one_mem

/-- The mixed correction [x,r][y,r] at k = 6 misses the centrality condition
in every one of the seven preceding tests: it already fails to commute with x. -/
theorem mixed_readings :
    let u := powerCandidate 6 * (dx * dy)
    (∀ i : Fin 6, (matrix i).action u * (matrix i).action X ≠
      (matrix i).action X * (matrix i).action u) ∧ perm u * perm X ≠ perm X * perm u := by
  decide +kernel

private def seven : F →* Equiv.Perm (Fin 7) := FreeGroup.lift fun i =>
  if i = 0 then [0,1].formPerm * [2,6].formPerm * [3,5,4].formPerm
  else [0,1,2,3,4,5,6].formPerm

/-- Mixing the two directions in this order still fails in a seven-point action
for whole residue classes of all three exponents. -/
theorem mixed_family {k j h : ℤ} (hk : k % 7 = 6) (hj : j % 5 = 1) (hh : h % 4 = 1) :
    let u := powerCandidate k * (dx^j * dy^h)
    Block r f u ∧ ¬ Block u r e := by
  dsimp only
  have cert : (seven r)^7 = 1 ∧ (seven e)^7 ≠ 1 ∧ (seven dx)^5 = 1 ∧ (seven dy)^4 = 1 ∧
      seven (powerCandidate 6) * (seven dx * seven dy) = 1 := by decide +kernel
  obtain ⟨rp,apart,xp,yp,base⟩ := cert
  have left : Block r f (powerCandidate k * (dx^j * dy^h)) := by
    apply MiddleCorrections.corrected_left
    exact MiddleCorrections.corrections.mul_mem
      (MiddleCorrections.corrections.zpow_mem (Subgroup.subset_normalClosure (Set.mem_insert ..)) j)
      (MiddleCorrections.corrections.zpow_mem (Subgroup.subset_normalClosure
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))) h)
  refine ⟨left,?_⟩
  have killed : seven (powerCandidate k * (dx^j * dy^h)) = 1 := by
    simp only [powerCandidate, map_mul, map_zpow]
    rw [zpow_eq_zpow_emod' k rp,zpow_eq_zpow_emod' j xp,zpow_eq_zpow_emod' h yp]
    change seven f * (seven r)^(k % 7) * ((seven dx)^(j % 5) * (seven dy)^(h % 4)) = 1
    rw [hk,hj,hh,zpow_one,zpow_one]
    simpa only [powerCandidate,map_mul,map_zpow] using base
  intro right
  have c := (right_iff_conj ((block_iff_matches ..).mp left)).mp ((block_iff_matches ..).mp right)
  have eq := (conj_in_image seven killed c).pow 7
  exact apart (isConj_one_right.mp (rp ▸ eq))

open Lean in
run_cmd do
  for n in [``all_powers_with_errors, ``all_powers, ``mixed_readings, ``mixed_family] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.SingleCorrection
