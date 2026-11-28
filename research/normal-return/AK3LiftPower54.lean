import AK3LiftPower48

/-! Scalar middle words at exponent 54 and an exact description of the surviving exponents. -/
namespace AK3.Lift.Power54
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord

abbrev M (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

def probe29 : F →* (M 29)ˣ := FreeGroup.lift fun i =>
  if i = 0 then ⟨!![0,27;1,5], !![17,1;14,0], by decide +kernel, by decide +kernel⟩
  else ⟨!![1,0;19,1], !![1,0;10,1], by decide +kernel, by decide +kernel⟩

def probe47 : F →* (M 47)ˣ := FreeGroup.lift fun i =>
  if i = 0 then ⟨!![0,46;1,23], !![23,1;46,0], by decide +kernel, by decide +kernel⟩
  else ⟨!![1,12;25,19], !![19,35;22,1], by decide +kernel, by decide +kernel⟩

theorem images29 :
    ((probe29 f * (probe29 r)^24 : (M 29)ˣ) : M 29) = Matrix.scalar (Fin 2) 22 ∧
    (((probe29 r)^30 : (M 29)ˣ) : M 29) = Matrix.scalar (Fin 2) 2 ∧
    (probe29 r : M 29).trace = 7 ∧ (probe29 e : M 29).trace = 19 := by decide +kernel

theorem images47 :
    ((probe47 f * (probe47 r)^6 : (M 47)ˣ) : M 47) = Matrix.scalar (Fin 2) 1 ∧
    (((probe47 r)^8 : (M 47)ˣ) : M 47) = Matrix.scalar (Fin 2) 46 ∧
    (probe47 r : M 47).trace = 29 ∧ (probe47 e : M 47).trace = 25 := by decide +kernel

/-- If both the base value and the period are central, so is every value in the
residue class. This works for negative exponents as well. -/
theorem central_mul_zpow_at_residue {G : Type*} [Group G] {A B : G} {m a : ℕ}
    (base : A * B^a ∈ Subgroup.center G) (period : B^m ∈ Subgroup.center G)
    {k : ℤ} (hk : k % m = a) : A * B^k ∈ Subgroup.center G := by
  have decomp := Int.emod_add_mul_ediv k m
  rw [hk] at decomp
  have split : B^k = B^a * (B^m)^(k/m) := by
    conv_lhs => rw [← decomp]
    rw [zpow_add,zpow_mul,zpow_natCast,zpow_natCast]
  rw [split,← mul_assoc]
  exact (Subgroup.center G).mul_mem base ((Subgroup.center G).zpow_mem period _)

theorem central_at_residue {G : Type*} [Group G] (φ : F →* G) {m a : ℕ}
    (base : φ f * (φ r)^a ∈ Subgroup.center G) (period : (φ r)^m ∈ Subgroup.center G)
    {k : ℤ} (hk : k % m = a) : φ (powerCandidate k) ∈ Subgroup.center G := by
  rw [powerCandidate,map_mul,map_zpow]
  exact central_mul_zpow_at_residue base period hk

theorem central_of_scalar {p : ℕ} {A : (M p)ˣ} {s : ZMod p}
    (h : (A : M p) = Matrix.scalar (Fin 2) s) : A ∈ Subgroup.center (M p)ˣ := by
  apply Subgroup.mem_center_iff.mpr
  intro B
  apply Units.ext
  change (B : M p) * (A : M p) = (A : M p) * (B : M p)
  rw [h]
  exact (Matrix.scalar_comm s (Commute.all s) (B : M p)).symm

private theorem separate29 : ¬ IsConj (probe29 r) (probe29 e) := by
  intro h
  have traces := Power48.trace_of_conjugate h
  rw [images29.2.2.1,images29.2.2.2] at traces
  exact (by decide : (7 : ZMod 29) ≠ 19) traces

private theorem separate47 : ¬ IsConj (probe47 r) (probe47 e) := by
  intro h
  have traces := Power48.trace_of_conjugate h
  rw [images47.2.2.1,images47.2.2.2] at traces
  exact (by decide : (29 : ZMod 47) ≠ 25) traces

theorem noncentral_of_two_matches {u : F} (left : Matches r f u) (right : Matches u r e) :
    (¬ ∀ w, Commute (probe29 u) (probe29 w)) ∧ (¬ ∀ w, Commute (probe47 u) (probe47 w)) :=
  ⟨fun central => separate29 (central_image_test left right probe29 central),
   fun central => separate47 (central_image_test left right probe47 central)⟩

theorem right_excluded {k : ℤ} (hk : k % 30 = 24 ∨ k % 8 = 6) : ¬ Matches (powerCandidate k) r e := by
  intro right
  obtain ⟨test29,test47⟩ := noncentral_of_two_matches (power_left k) right
  rcases hk with h | h
  · have hz := central_at_residue probe29 (central_of_scalar images29.1) (central_of_scalar images29.2.1) h
    exact test29 (fun w => (Subgroup.mem_center_iff.mp hz (probe29 w)).symm)
  · have hz := central_at_residue probe47 (central_of_scalar images47.1) (central_of_scalar images47.2.1) h
    exact test47 (fun w => (Subgroup.mem_center_iff.mp hz (probe47 w)).symm)

theorem quotient_not_conjugate {k : ℤ} (hk : k % 30 = 24 ∨ k % 8 = 6) :
    ¬ IsConj (rowProjection (powerCandidate k) r) (rowProjection (powerCandidate k) e) :=
  fun h => right_excluded hk ((right_iff_conj (power_left k)).mpr h)

theorem at_fifty_four : Block r f (powerCandidate 54) ∧ ¬ Block (powerCandidate 54) r e :=
  ⟨(block_iff_matches ..).mpr (power_left 54),
    fun h => right_excluded (k := 54) (by decide) ((block_iff_matches ..).mp h)⟩

def survivesHere (k : ℤ) : Bool :=
  Power48.survivesHere k && decide (k % 30 ≠ 24 ∧ k % 8 ≠ 6)

private theorem periodic2520 (k : ℤ) : survivesHere (k % 2520) = survivesHere k := by
  simp only [survivesHere,Power48.periodic,Int.emod_emod_of_dvd k (by decide : (30 : ℤ) ∣ 2520),
    Int.emod_emod_of_dvd k (by decide : (8 : ℤ) ∣ 2520)]

set_option maxRecDepth 20000 in
/-- Exact for the finite tests accumulated through this module. -/
theorem survives_iff (k : ℤ) :
    survivesHere k = true ↔ k % 180 = 0 ∧ k % 7 ≠ 1 ∧ k % 7 ≠ 2 := by
  have check : ∀ i : Fin 2520, survivesHere (i.val : ℤ) = true ↔
      (i.val : ℤ) % 180 = 0 ∧ (i.val : ℤ) % 7 ≠ 1 ∧ (i.val : ℤ) % 7 ≠ 2 := by decide +kernel
  let i : Fin 2520 := ⟨(k % 2520).toNat,by omega⟩
  have rep : (i.val : ℤ) = k % 2520 := by dsimp [i]; omega
  simpa only [rep,periodic2520,Int.emod_emod_of_dvd k (by decide : (180 : ℤ) ∣ 2520),
    Int.emod_emod_of_dvd k (by decide : (7 : ℤ) ∣ 2520)] using check i

/-- A successful right block must have a nonzero exponent divisible by 180. -/
theorem necessary {k : ℤ} (right : Matches (powerCandidate k) r e) :
    k ≠ 0 ∧ 180 ∣ k ∧ k % 7 ≠ 1 ∧ k % 7 ≠ 2 := by
  obtain ⟨nonzero,old⟩ := Power48.necessary right
  have h₃₀ : k % 30 ≠ 24 := fun h => right_excluded (Or.inl h) right
  have h₈ : k % 8 ≠ 6 := fun h => right_excluded (Or.inr h) right
  have pass : survivesHere k = true := by simp [survivesHere,old,h₃₀,h₈]
  obtain ⟨multiple,h₁,h₂⟩ := (survives_iff k).mp pass
  exact ⟨nonzero,Int.dvd_of_emod_eq_zero multiple,h₁,h₂⟩

theorem periodic (k : ℤ) : survivesHere (k % 1260) = survivesHere k := by
  apply Bool.eq_iff_iff.mpr
  simp only [survives_iff,Int.emod_emod_of_dvd k (by decide : (180 : ℤ) ∣ 1260),
    Int.emod_emod_of_dvd k (by decide : (7 : ℤ) ∣ 1260)]

theorem survivors_per_period :
    ((List.range 1260).filter (fun n => survivesHere n)) = [0,180,360,720,900] := by decide +kernel

theorem next_positive : survivesHere 180 = true ∧
    ∀ k : ℤ, 0 < k → k < 180 → survivesHere k = false := by
  refine ⟨by decide +kernel,fun k lo hi => ?_⟩
  have failed : survivesHere k ≠ true := fun h => by
    have multiple := ((survives_iff k).mp h).1
    omega
  exact Bool.eq_false_iff.mpr failed

open Lean in
run_cmd do
  for n in [``images29,``images47,``central_at_residue,``noncentral_of_two_matches,``right_excluded,
      ``quotient_not_conjugate,``at_fifty_four,``survives_iff,``necessary,``periodic,
      ``survivors_per_period,``next_positive] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.Power54
