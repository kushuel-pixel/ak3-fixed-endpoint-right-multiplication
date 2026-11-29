import AK3LiftCubicMixedTriples

/-! A signed commutator correction with unchanged Laurent reading. -/
namespace AK3.Lift.CubicFourPathRepair

open DeepReturn CubicTrial CubicConjugators CubicMixedTriples
open CubicShiftEquation (evaluate)

set_option maxRecDepth 20000

private def pair (a b : ℤ) : List (ℤ × ℤ) :=
  [(a,1),(b,1),(a,-1),(b,-1)]

private def signedPair (gap : ℤ) (p : ℤ × ℤ) :=
  if p.2 = 0 then [] else if 0 < p.2 then pair p.1 (p.1+gap) else pair (p.1+gap) p.1

private def atGap (gap : ℤ) (ns : List ℤ) :=
  (CubicBoundary.indexed 0 ns).flatMap (signedPair gap)

private def correction (width : ℕ) (text : String) :=
  let counts := CubicBoundary.decodeShiftCounts text
  atGap 1 (counts.take width) ++ atGap 2 (counts.drop width)

/-- Gap one precedes gap two; within each gap the left shift increases from zero. -/
def repairFactors := correction 14 (include_str "cubic_shift_four_path_repair.txt")
def jointFactors := correction 28 (include_str "cubic_shift_two_quartets.txt")

def repairedWord := shiftProduct repairFactors * radius8646Word
def jointWord := shiftProduct jointFactors * radius8646Word

private theorem product_append (xs ys : List (ℤ × ℤ)) :
    shiftProduct (xs ++ ys) = shiftProduct xs * shiftProduct ys := by
  induction xs with
  | nil => simp [shiftProduct]
  | cons p xs ih => rcases p with ⟨k,n⟩; simp [shiftProduct,ih,mul_assoc]

variable {R : Type*} [CommRing R] (b : Rˣ)

private theorem evaluate_append (xs ys : List (ℤ × ℤ)) :
    evaluate b (xs ++ ys) = evaluate b xs + evaluate b ys := by
  induction xs with
  | nil => simp [evaluate]
  | cons p xs ih => rcases p with ⟨k,n⟩; simp [evaluate,ih,add_assoc]

private theorem evaluate_pairs (gap : ℤ) (xs : List (ℤ × ℤ)) :
    evaluate b (xs.flatMap (signedPair gap)) = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.flatMap_cons,evaluate_append,ih,add_zero]
    unfold signedPair
    split
    · rfl
    · split <;> simp [pair,evaluate]

/-- In any commutative coefficient ring either correction preserves the signed Laurent reading. -/
theorem same_laurent_reading (xs : List (ℤ × ℤ)) :
    evaluate b (repairFactors ++ xs) = evaluate b xs ∧ evaluate b (jointFactors ++ xs) = evaluate b xs := by
  simp [repairFactors,jointFactors,correction,atGap,evaluate_append,evaluate_pairs]

theorem repair_signature : repairFactors.length = 68 ∧ shiftParity repairFactors = 0 := by decide +kernel

theorem joint_signature : jointFactors.length = 156 ∧ shiftParity jointFactors = 0 := by decide +kernel

attribute [local irreducible] radius8646Factors in
private theorem at180_of_prefix (xs : List (ℤ × ℤ)) (h : shiftParity xs = 0) :
    let w := shiftProduct xs * radius8646Word
    at180 (w*r*w⁻¹) = at180 e := by
  have eq : shiftProduct xs * radius8646Word = shiftProduct (xs ++ radius8646Factors) * trialWord := by
    rw [product_append]
    exact (mul_assoc _ _ _).symm
  dsimp only
  rw [eq]
  apply CubicBoundary.at180_of_parity
  simpa only [parity_append,h,radius8646_signature.2.2] using (show (0 : BitVec 4) ^^^ 7 = 7 by decide)

attribute [local irreducible] radius8646Word repairFactors in
theorem repaired_at_180 : at180 (repairedWord*r*repairedWord⁻¹) = at180 e := by
  unfold repairedWord
  exact at180_of_prefix repairFactors repair_signature.2

attribute [local irreducible] radius8646Word jointFactors in
theorem joint_at_180 : at180 (jointWord*r*jointWord⁻¹) = at180 e := by
  unfold jointWord
  exact at180_of_prefix jointFactors joint_signature.2

open Lean in
run_cmd do
  for n in [``same_laurent_reading,``repair_signature,``joint_signature,``repaired_at_180,``joint_at_180] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicFourPathRepair
