import AK3LiftPower40
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Two finite images of the same middle word at exponent 48. -/
namespace AK3.Lift.Power48
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord

/-- The action of two fractional linear maps on the residues modulo 29 and infinity (29). -/
def permProbe : F →* Equiv.Perm (Fin 30) := FreeGroup.lift fun i =>
  if i = 0 then
    [0,24,8,26,3,25,7,6,16,2,4,18,27,23,19,28,13,15,1,11,10,21,14,20,9,22,17,29].formPerm
  else
    [0,11,7,1,16,23,12,29,14,3,10,25,19,15,26].formPerm *
    [2,22,6,8,5,13,21,18,20,4,24,17,27,28,9].formPerm

set_option maxRecDepth 10000 in
theorem perm_images :
    permProbe f * (permProbe r)^18 = 1 ∧ (permProbe r)^30 = 1 ∧
    ((permProbe r)^2) 0 = 6 ∧ (permProbe e)^2 = 1 := by decide +kernel

private theorem perm_separates : ¬ IsConj (permProbe r) (permProbe e) := by
  intro h
  have squares := h.pow 2
  rw [perm_images.2.2.2] at squares
  have atZero := perm_images.2.2.1
  rw [isConj_one_left.mp squares] at atZero
  exact (by decide : (0 : Fin 30) ≠ 6) atZero

abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 19)

private def xMatrix : Mˣ where
  val := !![0,18;1,6]
  inv := !![6,1;18,0]
  val_inv := by decide +kernel
  inv_val := by decide +kernel

private def yMatrix : Mˣ where
  val := !![18,18;18,17]
  inv := !![17,1;1,18]
  val_inv := by decide +kernel
  inv_val := by decide +kernel

def matrixProbe : F →* Mˣ := FreeGroup.lift fun i => if i = 0 then xMatrix else yMatrix

theorem matrix_images :
    matrixProbe f * (matrixProbe r)^3 = 1 ∧ (matrixProbe r)^9 = 1 ∧
    (matrixProbe r : M).trace = 3 ∧ (matrixProbe e : M).trace = 10 := by decide +kernel

/-- Traces in any finite matrix dimension agree for conjugate units. -/
theorem trace_of_conjugate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {A B : (Matrix ι ι R)ˣ} (h : IsConj A B) : (A : Matrix ι ι R).trace = (B : Matrix ι ι R).trace := by
  obtain ⟨g,heq⟩ := isConj_iff.mp h
  have traces := congrArg (fun a : (Matrix ι ι R)ˣ => (a : Matrix ι ι R).trace) heq
  exact (Matrix.trace_units_conj g (A : Matrix ι ι R)).symm.trans traces

private theorem matrix_separates : ¬ IsConj (matrixProbe r) (matrixProbe e) := by
  intro h
  have traces := trace_of_conjugate h
  rw [matrix_images.2.2.1,matrix_images.2.2.2] at traces
  exact (by decide : (3 : ZMod 19) ≠ 10) traces

private theorem kills_at_residue {G : Type*} [Group G] (φ : F →* G) {m a : ℕ}
    (atResidue : φ f * (φ r)^a = 1) (period : (φ r)^m = 1)
    {k : ℤ} (hk : k % m = a) : φ (powerCandidate k) = 1 := by
  rw [powerCandidate,map_mul,map_zpow,zpow_eq_zpow_emod' k period,hk,zpow_natCast]
  exact atResidue

/-- For each residue class the corresponding image factors through the quotient by f*r^k. -/
theorem quotient_not_conjugate {k : ℤ} (hk : k % 30 = 18 ∨ k % 9 = 3) :
    ¬ IsConj (rowProjection (powerCandidate k) r) (rowProjection (powerCandidate k) e) := by
  intro h
  rcases hk with h₃₀ | h₉
  · exact perm_separates (conj_in_image permProbe
      (kills_at_residue permProbe perm_images.1 perm_images.2.1 h₃₀) h)
  · exact matrix_separates (conj_in_image matrixProbe
      (kills_at_residue matrixProbe matrix_images.1 matrix_images.2.1 h₉) h)

theorem right_excluded {k : ℤ} (hk : k % 30 = 18 ∨ k % 9 = 3) : ¬ Matches (powerCandidate k) r e :=
  fun h => quotient_not_conjugate hk ((right_iff_conj (power_left k)).mp h)

theorem at_forty_eight : Block r f (powerCandidate 48) ∧ ¬ Block (powerCandidate 48) r e :=
  ⟨(block_iff_matches ..).mpr (power_left 48),
    fun h => right_excluded (k := 48) (by decide) ((block_iff_matches ..).mp h)⟩

theorem noncentral_of_two_matches {u : F} (left : Matches r f u) (right : Matches u r e) :
    (¬ ∀ w, Commute (permProbe u) (permProbe w)) ∧
    (¬ ∀ w, Commute (matrixProbe u) (matrixProbe w)) :=
  ⟨fun central => perm_separates (central_image_test left right permProbe central),
   fun central => matrix_separates (central_image_test left right matrixProbe central)⟩

def survivesHere (k : ℤ) : Bool :=
  Power40.survivesHere k && decide (k % 30 ≠ 18 ∧ k % 9 ≠ 3)

theorem necessary {k : ℤ} (right : Matches (powerCandidate k) r e) :
    k ≠ 0 ∧ survivesHere k = true := by
  obtain ⟨nonzero,old⟩ := Power40.necessary right
  have h₃₀ : k % 30 ≠ 18 := fun h => right_excluded (Or.inl h) right
  have h₉ : k % 9 ≠ 3 := fun h => right_excluded (Or.inr h) right
  exact ⟨nonzero,by simp [survivesHere,old,h₃₀,h₉]⟩

theorem periodic (k : ℤ) : survivesHere (k % 2520) = survivesHere k := by
  simp only [survivesHere,Power40.periodic,Int.emod_emod_of_dvd k (by decide : (30 : ℤ) ∣ 2520),
    Int.emod_emod_of_dvd k (by decide : (9 : ℤ) ∣ 2520)]

set_option maxRecDepth 10000 in
theorem survivors_per_period : ((List.range 2520).countP (fun n => survivesHere n)) = 35 := by
  decide +kernel

theorem next_positive : survivesHere 54 = true ∧
    ∀ k : ℤ, 0 < k → k < 54 → survivesHere k = false := by
  have check : ∀ i : Fin 53, survivesHere ((i.val:ℤ)+1) = false := by decide +kernel
  refine ⟨by decide +kernel,fun k lo hi => ?_⟩
  let i : Fin 53 := ⟨(k-1).toNat,by omega⟩
  have restore : (i.val:ℤ)+1 = k := by dsimp [i]; omega
  simpa only [restore] using check i

open Lean in
run_cmd do
  for n in [``perm_images,``matrix_images,``quotient_not_conjugate,``right_excluded,``at_forty_eight,
      ``noncentral_of_two_matches,``necessary,``periodic,``survivors_per_period,``next_positive] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.Power48
