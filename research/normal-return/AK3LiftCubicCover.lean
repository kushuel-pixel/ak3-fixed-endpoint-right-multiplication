import AK3LiftXSquare

/-! Cyclic lifts of permutations and the last class of x² modulo A³. -/
namespace AK3.Lift.CubicCover

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx)

set_option maxRecDepth 16000

/-- Above each base point, the permutation adds its assigned shift on the sheet. -/
def lift {I M : Type*} [AddGroup M] (σ : Equiv.Perm I) (shift : I → M) : Equiv.Perm (I × M) where
  toFun p := (σ p.1, p.2 + shift p.1)
  invFun p := (σ.symm p.1, p.2 - shift (σ.symm p.1))
  left_inv := by rintro ⟨i,z⟩; simp
  right_inv := by rintro ⟨i,z⟩; simp

theorem lift_mul {I M : Type*} [AddGroup M] (σ τ : Equiv.Perm I) (a b : I → M) :
    lift σ a * lift τ b = lift (σ * τ) (fun i => b i + a (τ i)) := by
  ext ⟨i,z⟩ : 1
  change (σ (τ i), (z + b i) + a (τ i)) = (σ (τ i), z + (b i + a (τ i)))
  rw [add_assoc]

theorem lift_fixed_iff {I M : Type*} [AddGroup M] (σ : Equiv.Perm I) (a : I → M) (i : I) (z : M) :
    lift σ a (i,z) = (i,z) ↔ σ i = i ∧ a i = 0 := by
  change (σ i, z + a i) = (i,z) ↔ _
  simp

/-- A homomorphism with Aᵐ = 1 reads a correction from its image in that quotient. -/
private theorem read {G : Type*} [Group G] (φ : F →* G) {m : ℕ} (h : (φ dx)^m = 1)
    {c v : F} (same : rowProjection (dx^m) c = rowProjection (dx^m) v) : φ c = φ v := by
  have sub : rowNormal (dx^m) ≤ φ.ker := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (by change φ (dx^m) = 1; rwa [map_pow]))
  exact congrArg (QuotientGroup.lift _ φ sub) same

private theorem normal_of_same_image {m : ℕ} {v c : F} (hv : v ∈ rowNormal dx)
    (same : rowProjection (dx^m) c = rowProjection (dx^m) v) : c ∈ rowNormal dx := by
  let π := rowProjection dx
  have ha : π dx = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  exact (QuotientGroup.eq_one_iff _).mp
    ((read π (by rw [ha,one_pow]) same).trans ((QuotientGroup.eq_one_iff _).mpr hv))

/-- A certificate for any correction word v also excludes every correction with
the same image modulo Aᵐ. The conjugators in v are unrestricted. -/
theorem of_separating_action {G : Type*} [Group G] (φ : F →* G) (k : ℤ) {m : ℕ} {v c : F}
    (hv : v ∈ rowNormal dx) (period : (φ dx)^m = 1) (killed : φ (powerCandidate k * v) = 1)
    (apart : ¬ IsConj (φ r) (φ e)) (same : rowProjection (dx^m) c = rowProjection (dx^m) v) :
    Block r f (powerCandidate k * c) ∧ ¬ Block (powerCandidate k * c) r e := by
  obtain ⟨left,right⟩ := AnchorWords.arbitrary_correction k (normal_of_same_image hv same)
  refine ⟨left,fun path => apart (conj_in_image φ ?_ (right.mp path))⟩
  rw [map_mul,read φ period same,← map_mul]
  exact killed

/-- Central images suffice, including when the two endpoint images are
distinguished by a linear invariant before quotienting by the center. -/
theorem of_central_action {G : Type*} [Group G] (φ : F →* G) (k : ℤ) {m : ℕ} {v c : F}
    (hv : v ∈ rowNormal dx) (period : (φ dx)^m ∈ Subgroup.center G)
    (middle : φ (powerCandidate k * v) ∈ Subgroup.center G) (apart : ¬ IsConj (φ r) (φ e))
    (same : rowProjection (dx^m) c = rowProjection (dx^m) v) :
    Block r f (powerCandidate k * c) ∧ ¬ Block (powerCandidate k * c) r e := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  let ψ := q.comp φ
  have per : (ψ dx)^m = 1 := by
    change (q (φ dx))^m = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr period
  have central : φ (powerCandidate k * c) ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change ψ (powerCandidate k * c) = 1
    rw [map_mul,read ψ per same,← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr middle
  have left := (AnchorWords.arbitrary_correction k (normal_of_same_image hv same)).1
  exact ⟨left, fun right => apart (central_image_test ((block_iff_matches ..).mp left)
    ((block_iff_matches ..).mp right) φ (fun w => (Subgroup.mem_center_iff.mp central (φ w)).symm))⟩

abbrev Point := Fin 4 × ZMod 5

def action : F →* Equiv.Perm Point := FreeGroup.lift fun i =>
  if i = 0 then lift ([0,1,2,3] : List (Fin 4)).formPerm ![4,1,1,0]
  else lift ([0,1,2] : List (Fin 4)).formPerm ![1,0,0,0]

set_option maxRecDepth 24000 in
theorem readings :
    (action dx)^3 = 1 ∧ action (powerCandidate 6 * XSquare.correction 2 1 2) = 1 ∧
    (∀ p : Point, action r p = p ↔ p.1 = 0 ∨ p.1 = 1) ∧
    (∀ p : Point, action e p ≠ p) ∧ Commute ((action X)^4) (action dx) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (action X)^4 * action dx = action dx * (action X)^4
    decide +kernel

private theorem apart : ¬ IsConj (action r) (action e) := by
  rintro h
  obtain ⟨z,hz⟩ := isConj_iff.mp h
  let p : Point := (0,0)
  have fix : action r p = p := (readings.2.2.1 p).mpr (Or.inl rfl)
  apply readings.2.2.2.1 (z p)
  rw [← hz]
  change z (action r (z.symm (z p))) = z p
  rw [z.symm_apply_apply,fix]

def correction (g : F) (i j l : ℤ) : F := dx^i * (g * dx^j * g⁻¹) * dx^l

theorem correction_mem (g : F) (i j l : ℤ) : correction g i j l ∈ rowNormal dx := by
  let N := rowNormal dx
  have ha : dx ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
  exact N.mul_mem (N.mul_mem (N.zpow_mem ha i)
    (Subgroup.Normal.conj_mem (H := N) inferInstance _ (N.zpow_mem ha j) g)) (N.zpow_mem ha l)

/-- Test a new conjugator using just its action on the twenty points. -/
theorem exceptional_class (g : F) (comm : Commute ((action (X^2))⁻¹ * action g) (action dx))
    {i j l : ℤ} (hi : i % 3 = 2) (hj : j % 3 = 1) (hl : l % 3 = 2) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction g i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  refine of_separating_action action 6 (correction_mem g i j l) readings.1 ?_ apart same
  have conj : action g * action dx * (action g)⁻¹ =
      action (X^2) * action dx * (action (X^2))⁻¹ := by
    calc
      _ = action (X^2) * (((action (X^2))⁻¹ * action g) * action dx) * (action g)⁻¹ := by group
      _ = _ := by rw [comm.eq]; group
  have reduce (z : ℤ) (a : ℤ) (h : z % 3 = a) : (action dx)^z = (action dx)^a := by
    rw [zpow_eq_zpow_emod' z readings.1]
    exact congrArg (fun n : ℤ => (action dx)^n) h
  have ref := readings.2.1
  simp only [XSquare.correction,map_mul,map_zpow,zpow_one,map_inv] at ref
  simp only [correction,map_mul,map_zpow,map_inv]
  rw [reduce i 2 hi,reduce j 1 hj,reduce l 2 hl,zpow_one,conj]
  exact ref

/-- All 27 residue triples for x², with arbitrary insertions from the normal closure of A³. -/
theorem all_mod_three (i j l : ℤ) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (XSquare.correction i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  by_cases covered : i % 3 ≠ 2 ∨ j % 3 ≠ 1 ∨ l % 3 ≠ 2
  · exact XSquare.of_same_image_mod_three i j l covered same
  · exact exceptional_class (X^2) (by simp [Commute]) (by omega) (by omega) (by omega) same

/-- For the last triple the same certificate works for every x^(4t+2). -/
theorem exceptional_x_powers (t : ℤ) {i j l : ℤ} (hi : i % 3 = 2) (hj : j % 3 = 1) (hl : l % 3 = 2)
    {c : F} (same : rowProjection (dx^(3 : ℕ)) c =
      rowProjection (dx^(3 : ℕ)) (correction (X^(4*t+2)) i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  apply exceptional_class _ _ hi hj hl same
  rw [map_pow,map_zpow,add_comm (4*t),zpow_add,zpow_mul]
  simpa using readings.2.2.2.2.zpow_left t

/-- Modulo A³, exterior powers of A on either side of x² in the
conjugator still allow arbitrary interior and exterior exponents. -/
theorem conjugator_class_mod_three {g : F} (a b : ℤ)
    (hg : rowProjection (dx^(3 : ℕ)) g = rowProjection (dx^(3 : ℕ)) (dx^a * X^2 * dx^b))
    (i j l : ℤ) :
    let u := powerCandidate 6 * correction g i j l
    Block r f u ∧ ¬ Block u r e := by
  apply all_mod_three (i+a) j (l-a)
  simp only [correction,XSquare.correction,map_mul,map_inv,map_pow,map_zpow,hg,zpow_add,zpow_sub]
  group

private abbrev a20 := action dx
private abbrev t20 := action (powerCandidate 6)
private def flipWord : F := X * Y * X * (Y^2)⁻¹ * X⁻¹

private theorem targets (s : Fin 3) :
    (t20⁻¹ * a20^s.val ≠ 1) ∧ ((t20⁻¹ * a20^s.val)^3 = 1 ↔ s.val = 2) := by
  fin_cases s <;> decide +kernel

private theorem orient {j : ℤ} (hj : j % 3 ≠ 0) :
    ∃ b : F, action b * a20^j * (action b)⁻¹ = a20 := by
  rw [zpow_eq_zpow_emod' j readings.1]
  rcases (show j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h
  · exact ⟨1,by simp [h]⟩
  · refine ⟨flipWord,?_⟩
    change action flipWord * a20^(j % 3) * (action flipWord)⁻¹ = a20
    rw [h]
    decide +kernel

/-- Exact scope of the identity test in this action as the conjugator varies.
The witnessing word may depend on all three exponents. -/
theorem exists_killed_iff (i j l : ℤ) :
    (∃ g : F, action (powerCandidate 6 * correction g i j l) = 1) ↔
      j % 3 ≠ 0 ∧ (i+l) % 3 = 1 := by
  constructor
  · rintro ⟨g,h⟩
    rw [map_mul] at h
    have t := (eq_inv_of_mul_eq_one_right h).symm
    simp only [correction,map_mul,map_zpow,map_inv] at t
    let b := a20^i * action g
    let s : Fin 3 := ⟨((-(i+l)) % 3).toNat,by omega⟩
    have hs : (s.val : ℤ) = (-(i+l)) % 3 := Int.toNat_of_nonneg (by omega)
    have exp : a20^s.val = a20^(-(i+l)) := by
      rw [← zpow_natCast,hs]
      exact (zpow_eq_zpow_emod' (-(i+l)) readings.1).symm
    have eq : t20⁻¹ * a20^s.val = b * a20^j * b⁻¹ := by
      rw [exp]
      change (action (powerCandidate 6))⁻¹ * a20^(-(i+l)) = _
      rw [t]
      dsimp only [b,a20]
      group
    have cubed : (a20^j)^3 = 1 := by
      calc
        (a20^j)^3 = (a20^j)^(3 : ℤ) := rfl
        _ = a20^(j*3) := (zpow_mul _ _ _).symm
        _ = a20^(3*j) := by rw [mul_comm j]
        _ = (a20^(3 : ℕ))^j := zpow_mul _ (3 : ℤ) j
        _ = 1 := by rw [readings.1,one_zpow]
    have htwo := (targets s).2.mp (by rw [eq,conj_pow,cubed]; simp)
    refine ⟨?_,by omega⟩
    intro zero
    have vanished : a20^j = 1 := by
      rw [zpow_eq_zpow_emod' j readings.1]
      change a20^(j%3) = 1
      rw [zero,zpow_zero]
    exact (targets s).1 (by rw [eq,vanished]; simp)
  · rintro ⟨hj,hs⟩
    obtain ⟨b,hb⟩ := orient hj
    refine ⟨dx^(2-i) * X^2 * b,?_⟩
    have rempow : a20^(i+l-2) = a20^(2 : ℤ) := by
      rw [zpow_eq_zpow_emod' (i+l-2) readings.1]
      exact congrArg (fun n : ℤ => a20^n) (by change (i+l-2)%3 = 2; omega)
    have ref := readings.2.1
    simp only [XSquare.correction,map_mul,map_inv,map_zpow,zpow_one] at ref
    simp only [correction,map_mul,map_inv,map_zpow]
    change t20 * (a20^i * ((a20^(2-i) * action (X^2) * action b) * a20^j *
      (a20^(2-i) * action (X^2) * action b)⁻¹) * a20^l) = 1
    calc
      _ = t20 * (a20^(2 : ℤ) * (action (X^2) * (action b * a20^j * (action b)⁻¹) *
          (action (X^2))⁻¹) * a20^(i+l-2)) := by group
      _ = 1 := by rw [hb,rempow]; exact ref

open Lean in
run_cmd do
  for n in [``lift_mul, ``lift_fixed_iff, ``of_separating_action, ``of_central_action, ``correction_mem, ``readings,
      ``exceptional_class, ``all_mod_three, ``exceptional_x_powers, ``conjugator_class_mod_three,
      ``exists_killed_iff] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicCover
