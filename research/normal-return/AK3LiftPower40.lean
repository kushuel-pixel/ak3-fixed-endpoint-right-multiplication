import AK3LiftPower22

/-! A second action on the projective line over F₁₃ separates the middle word f*r^40. -/
namespace AK3.Lift.Power40
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord

/-- The residues 0 through 12 and the point at infinity (13). Unlike the
action for exponent 22, x permutes all fourteen points in a single cycle. -/
def probe : F →* Equiv.Perm (Fin 14) := FreeGroup.lift fun i =>
  if i = 0 then [0,6,5,7,1,10,11,12,8,2,4,3,9,13].formPerm
  else [0,7,10,9,12,6,13].formPerm * [1,11,2,4,8,5,3].formPerm

theorem images :
    probe f * (probe r)^4 = 1 ∧ (probe r)^12 = 1 ∧
    (∀ i : Fin 14, probe r i = i ↔ i = 7 ∨ i = 10) ∧
    (∀ i : Fin 14, probe e i ≠ i) := by decide +kernel

private theorem separate : ¬ IsConj (probe r) (probe e) :=
  fun h => Power22.nonconjugate_of_fixed images.2.2.2 ((images.2.2.1 7).mpr (Or.inl rfl)) h.symm

/-- This test also applies to arbitrary intermediate words, before choosing
the family f*r^k: a successful word cannot act centrally here. -/
theorem noncentral_of_two_matches {u : F} (left : Matches r f u) (right : Matches u r e) :
    ¬ ∀ w, Commute (probe u) (probe w) :=
  fun central => separate (central_image_test left right probe central)

theorem kills_candidate {k : ℤ} (hk : k % 12 = 4) : probe (powerCandidate k) = 1 := by
  rw [powerCandidate,map_mul,map_zpow,zpow_eq_zpow_emod' k images.2.1]
  change probe f * (probe r)^(k % 12) = 1
  rw [hk]
  exact images.1

theorem quotient_not_conjugate {k : ℤ} (hk : k % 12 = 4) :
    ¬ IsConj (rowProjection (powerCandidate k) r) (rowProjection (powerCandidate k) e) :=
  fun h => separate (conj_in_image probe (kills_candidate hk) h)

theorem right_excluded {k : ℤ} (hk : k % 12 = 4) : ¬ Matches (powerCandidate k) r e :=
  fun h => quotient_not_conjugate hk ((right_iff_conj (power_left k)).mp h)

theorem at_forty : Block r f (powerCandidate 40) ∧ ¬ Block (powerCandidate 40) r e :=
  ⟨(block_iff_matches ..).mpr (power_left 40),
    fun h => right_excluded (k := 40) (by decide) ((block_iff_matches ..).mp h)⟩

/-- The earlier twelve actions together with this one. -/
def survivesHere (k : ℤ) : Bool := Power22.survivesHere k && decide (k % 12 ≠ 4)

theorem necessary {k : ℤ} (right : Matches (powerCandidate k) r e) :
    k ≠ 0 ∧ survivesHere k = true := by
  obtain ⟨nonzero,old⟩ := Power22.necessary right
  have residue : k % 12 ≠ 4 := fun h => right_excluded h right
  exact ⟨nonzero,by simp [survivesHere,old,residue]⟩

theorem periodic (k : ℤ) : survivesHere (k % 2520) = survivesHere k := by
  simp only [survivesHere,Power22.periodic,Int.emod_emod_of_dvd k (by decide : (12 : ℤ) ∣ 2520)]

set_option maxRecDepth 10000 in
theorem survivors_per_period : ((List.range 2520).countP (fun n => survivesHere n)) = 90 := by
  decide +kernel

theorem next_positive : survivesHere 48 = true ∧
    ∀ k : ℤ, 0 < k → k < 48 → survivesHere k = false := by
  have check : ∀ i : Fin 47, survivesHere ((i.val:ℤ)+1) = false := by decide +kernel
  refine ⟨by decide +kernel,fun k lo hi => ?_⟩
  let i : Fin 47 := ⟨(k-1).toNat,by omega⟩
  have restore : (i.val:ℤ)+1 = k := by dsimp [i]; omega
  simpa only [restore] using check i

open Lean in
run_cmd do
  for n in [``images,``noncentral_of_two_matches,``kills_candidate,``quotient_not_conjugate,
      ``right_excluded,``at_forty,``necessary,``periodic,``survivors_per_period,``next_positive] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.Power40
