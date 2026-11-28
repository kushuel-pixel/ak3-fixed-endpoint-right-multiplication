import AK3LiftMiddleWord

/-! A fourteen-point quotient separates r from e when f*r^22 is killed. -/
namespace AK3.Lift.Power22
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord

private abbrev P := Equiv.Perm (Fin 14)

/-- The projective line over F₁₃, labeled by its residues and 13 for infinity.
The two generators are given directly as permutations so the certificate
only needs arithmetic on fourteen points. -/
def probe : F →* P := FreeGroup.lift fun i =>
  if i = 0 then [0,2,8,12,5,7,13].formPerm * [1,11,3,10,4,9,6].formPerm
  else [0,8,4,1,10,5,13].formPerm * [2,9,3,7,6,12,11].formPerm

theorem images : probe f = (probe r)⁻¹ ∧ (probe r)^7 = 1 ∧
    (∀ i : Fin 14, probe r i ≠ i) ∧
    (∀ i : Fin 14, probe e i = i ↔ i = 1 ∨ i = 13) := by decide +kernel

private theorem nonconjugate_of_fixed {α : Type*} {a b : Equiv.Perm α} {p : α}
    (none : ∀ i, a i ≠ i) (fixed : b p = p) : ¬ IsConj a b := by
  rintro ⟨g,h⟩
  let c : Equiv.Perm α := g.val
  have eq := DFunLike.congr_fun h.eq (c.symm p)
  change c (a (c.symm p)) = b (c (c.symm p)) at eq
  rw [Equiv.apply_symm_apply,fixed] at eq
  exact none _ (c.injective (eq.trans (c.apply_symm_apply p).symm))

private theorem separate : ¬ IsConj (probe r) (probe e) :=
  nonconjugate_of_fixed images.2.2.1 ((images.2.2.2 1).mpr (Or.inl rfl))

theorem kills_candidate {k : ℤ} (hk : k % 7 = 1) : probe (powerCandidate k) = 1 := by
  rw [powerCandidate,map_mul,map_zpow,zpow_eq_zpow_emod' k images.2.1]
  change probe f * (probe r)^(k % 7) = 1
  rw [hk,zpow_one,images.1,inv_mul_cancel]

/-- The right-hand quotient itself has two different conjugacy classes. -/
theorem quotient_not_conjugate {k : ℤ} (hk : k % 7 = 1) :
    ¬ IsConj (rowProjection (powerCandidate k) r) (rowProjection (powerCandidate k) e) := by
  let lift := QuotientGroup.lift (rowNormal (powerCandidate k)) probe
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (kills_candidate hk)))
  have comp (w : F) : lift (rowProjection (powerCandidate k) w) = probe w := rfl
  intro h
  have mapped := lift.map_isConj h
  rw [comp,comp] at mapped
  exact separate mapped

theorem right_excluded {k : ℤ} (hk : k % 7 = 1) : ¬ Matches (powerCandidate k) r e :=
  fun h => quotient_not_conjugate hk ((right_iff_conj (power_left k)).mp h)

/-- The left block exists, but no right block takes r to e with this same u fixed. -/
theorem at_twenty_two :
    Block r f (powerCandidate 22) ∧ ¬ Block (powerCandidate 22) r e :=
  ⟨(block_iff_matches ..).mpr (power_left 22),
    fun h => right_excluded (k := 22) (by decide) ((block_iff_matches ..).mp h)⟩

/-- Remaining exponents after combining the preceding eleven tests with this one. -/
def survivesHere (k : ℤ) : Bool := survives k && decide (k % 7 ≠ 1)

theorem necessary {k : ℤ} (right : Matches (powerCandidate k) r e) :
    k ≠ 0 ∧ survivesHere k = true := by
  obtain ⟨nonzero,old⟩ := power_sieve k right
  have residue : k % 7 ≠ 1 := fun h => right_excluded h right
  exact ⟨nonzero,by simp [survivesHere,old,residue]⟩

theorem periodic (k : ℤ) : survivesHere (k % 2520) = survivesHere k := by
  simp only [survivesHere,sieve_period,Int.emod_emod_of_dvd k (by decide : (7 : ℤ) ∣ 2520)]

set_option maxRecDepth 10000 in
theorem survivors_per_period : ((List.range 2520).countP (fun n => survivesHere n)) = 120 := by
  decide +kernel

theorem next_positive : survivesHere 40 = true ∧
    ∀ k : ℤ, 0 < k → k < 40 → survivesHere k = false := by
  have check : ∀ i : Fin 39, survivesHere ((i.val:ℤ)+1) = false := by decide +kernel
  refine ⟨by decide +kernel,fun k lo hi => ?_⟩
  let i : Fin 39 := ⟨(k-1).toNat,by omega⟩
  have restore : (i.val:ℤ)+1 = k := by dsimp [i]; omega
  simpa only [restore] using check i

open Lean in
run_cmd do
  for n in [``images,``kills_candidate,``quotient_not_conjugate,``right_excluded,
      ``at_twenty_two,``necessary,``periodic,``survivors_per_period,``next_positive] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.Power22
