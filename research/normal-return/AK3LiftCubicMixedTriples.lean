import AK3LiftCubicRootTriples
import AK3LiftCubicShiftEquation

/-! Reading signed shift products in a translation group of arbitrary dimension. -/
namespace AK3.Lift.CubicMixedTriples

open DeepReturn MiddleWord RowBlocks CubicTarget CubicConjugators CubicTrial
open CubicShiftEquation (evaluate)
open Multiplicative

variable {V G : Type*} [AddCommGroup V] [Group G]

/-- The integer orbit records conjugation of the discrepancy by powers of y.
Only its initial value and adjacent steps need to be checked. -/
structure TranslationOrbit (V G : Type*) [AddCommGroup V] [Group G] where
  action : Q →* G
  translate : Multiplicative V →* G
  injective : Function.Injective translate
  orbit : ℤ → V
  endpoint : V →+ V
  initial : action (CubicTarget.project discrepancy) = translate (ofAdd (orbit 0))
  step (k : ℤ) : action (CubicTarget.project Y) * translate (ofAdd (orbit k)) * (action (CubicTarget.project Y))⁻¹ =
    translate (ofAdd (orbit (k+1)))
  readE (v : V) : action (CubicTarget.project e) * translate (ofAdd v) * (action (CubicTarget.project e))⁻¹ =
    translate (ofAdd (endpoint v))

variable (A : TranslationOrbit V G)

def total : List (ℤ × ℤ) → V
  | [] => 0
  | (k,n) :: xs => n • A.orbit k + total xs

private theorem read_shift (k : ℤ) :
    A.action (CubicTarget.project (translateD k)) = A.translate (ofAdd (A.orbit k)) := by
  let y := A.action (CubicTarget.project Y)
  let d := A.action (CubicTarget.project discrepancy)
  suffices h : y^k*d*(y^k)⁻¹ = A.translate (ofAdd (A.orbit k)) by
    simpa only [translateD,map_mul,map_zpow,map_inv,y,d] using h
  induction k using Int.induction_on with
  | zero => simpa [d] using A.initial
  | succ i ih =>
    rw [zpow_add,zpow_one,← A.step]
    change _ = y * _ * y⁻¹
    rw [← ih]
    group
  | pred i ih =>
    have back := A.step (-(i : ℤ)-1)
    rw [sub_add_cancel] at back
    change y * _ * y⁻¹ = _ at back
    rw [← ih] at back
    rw [zpow_sub,zpow_one,← inv_mul_cancel_left y (A.translate _)]
    rw [show y * A.translate (ofAdd (A.orbit (-(i : ℤ)-1))) =
      (y^(-(i : ℤ))*d*(y^(-(i : ℤ)))⁻¹)*y from mul_inv_eq_iff_eq_mul.mp back]
    group

private theorem read_product (xs : List (ℤ × ℤ)) :
    A.action (CubicTarget.project (shiftProduct xs)) = A.translate (ofAdd (total A xs)) := by
  induction xs with
  | nil => simp [shiftProduct,total]
  | cons p xs ih =>
    rcases p with ⟨k,n⟩
    simp only [shiftProduct,map_mul,map_zpow,read_shift A,ih,total,ofAdd_add,ofAdd_zsmul]

/-- The equation on all translation coordinates is equivalent to the endpoint
equality in the chosen representation of Q. -/
theorem conjugates_iff (xs : List (ℤ × ℤ)) :
    A.action (CubicTarget.project ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹)) =
      A.action (CubicTarget.project e) ↔ total A xs + A.orbit 0 = A.endpoint (total A xs) := by
  let h := shiftProduct xs
  have word : (h*trialWord)*r*(h*trialWord)⁻¹ = h*discrepancy*e*h⁻¹ := by unfold discrepancy; group
  change A.action (CubicTarget.project ((h*trialWord)*r*(h*trialWord)⁻¹)) = _ ↔ _
  rw [word]
  simp only [map_mul,map_inv,mul_inv_eq_iff_eq_mul]
  rw [← eq_mul_inv_iff_mul_eq]
  dsimp only [h]
  rw [read_product,A.initial,A.readE,← map_mul,← ofAdd_add]
  exact A.injective.eq_iff

private theorem project_total {R : Type*} [CommRing R] (L : V →+ R) (b : Rˣ)
    (reads : ∀ k : ℤ, L (A.orbit k) = ((b^k : Rˣ) : R) * L (A.orbit 0)) (xs : List (ℤ × ℤ)) :
    L (total A xs) = evaluate b xs * L (A.orbit 0) := by
  induction xs with
  | nil => simp [total,evaluate]
  | cons p xs ih =>
    rcases p with ⟨k,n⟩
    simp only [total,map_add,map_zsmul,reads k,ih,evaluate,zsmul_eq_mul,add_mul,mul_assoc]

/-- A successful conjugator after arbitrary allowed insertions must read the
target scalar in every eigencoordinate of the translation orbit. -/
theorem necessary_after_insertions {R : Type*} [CommRing R] (L : V →+ R) (b : Rˣ)
    (reads : ∀ k : ℤ, L (A.orbit k) = ((b^k : Rˣ) : R) * L (A.orbit 0))
    (target : V) (unique : ∀ h, h + A.orbit 0 = A.endpoint h → h = target)
    {c : F} (same : rowProjection cube c = rowProjection cube v) (xs : List (ℤ × ℤ))
    (hit : rowProjection (powerCandidate 6*c) ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) =
      rowProjection (powerCandidate 6*c) e) :
    evaluate b xs * L (A.orbit 0) = L target := by
  rw [← project_total A L b reads xs]
  exact congrArg L (unique _ ((conjugates_iff A xs).mp (congrArg A.action (witness_in_quotient same hit))))

set_option maxRecDepth 20000

/-- Pack each short line in base eight, with digit n+1 for signed count n. -/
private def lines : Array (ℤ × ℕ × ℕ) := eval% Id.run do
  let mut k : ℤ := -8646
  let mut rows := #[]
  for line in (include_str "cubic_shift_radius8646.txt").splitOn "\n" do
    let counts := CubicBoundary.decodeShiftCounts line
    unless counts.isEmpty do
      let digits := counts.foldr (fun n a => (n+1).toNat + 8*a) 0
      rows := rows.push (k,counts.length,digits)
      k := k + counts.length
  return rows

private def unpack (k : ℤ) (digits : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => []
  | n+1 => (k,(digits % 8 : ℕ) - (1 : ℤ)) :: unpack (k+1) (digits/8) n

private def blocks := lines.toList.map fun (k,n,digits) => unpack k digits n

def radius8646Factors := blocks.flatten
def radius8646Word : F := shiftProduct radius8646Factors * trialWord

private def signature (xs : List (ℤ × ℤ)) : ℕ × ℕ × BitVec 4 :=
  (xs.length,(xs.filter (fun p => p.2 != 0)).length,shiftParity xs)

private theorem parity_append (xs ys : List (ℤ × ℤ)) :
    shiftParity (xs ++ ys) = shiftParity xs ^^^ shiftParity ys := by
  induction xs with
  | nil => simp [shiftParity]
  | cons p xs ih =>
    rcases p with ⟨k,n⟩
    simp [shiftParity,ih,BitVec.xor_assoc]

private def combine (a b : ℕ × ℕ × BitVec 4) : ℕ × ℕ × BitVec 4 :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2 ^^^ b.2.2)

private theorem signature_flatten (bs : List (List (ℤ × ℤ))) :
    signature bs.flatten = (bs.map signature).foldr combine (0,0,0) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons,List.map_cons,List.foldr_cons,← ih]
    simp [signature,combine,List.filter_append,parity_append]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem radius8646_signature : radius8646Factors.length = 17293 ∧
    (radius8646Factors.filter (fun p => p.2 != 0)).length = 11593 ∧ shiftParity radius8646Factors = 7 := by
  have checked : (blocks.map signature).foldr combine (0,0,0) = (17293,11593,7) := by decide +kernel
  have h := (signature_flatten blocks).trans checked
  exact ⟨congrArg Prod.fst h,congrArg (fun p => p.2.1) h,congrArg (fun p => p.2.2) h⟩

attribute [local irreducible] radius8646Factors in
theorem radius8646_at_180 :
    at180 (radius8646Word*r*radius8646Word⁻¹) = at180 e := by
  unfold radius8646Word
  exact CubicBoundary.at180_of_parity radius8646Factors radius8646_signature.2.2

open Lean in
run_cmd do
  for n in [``conjugates_iff, ``necessary_after_insertions, ``radius8646_signature, ``radius8646_at_180] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicMixedTriples
