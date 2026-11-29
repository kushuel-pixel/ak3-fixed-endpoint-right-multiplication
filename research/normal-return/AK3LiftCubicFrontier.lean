import AK3LiftCubicFrontierAction
import AK3LiftCubicBoundary

/-! The ordered 721-factor word fails in the fixed quotient. -/
namespace AK3.Lift.CubicFrontier

open DeepReturn MiddleWord RowBlocks CubicTarget CubicConjugators CubicTrial
open CubicBoundary (frontierWord frontierFactors frontierCounts indexed)
open CubicFrontierAction (at71)
open CubicRowReading PackedMatrix
open scoped Matrix

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000
private instance : Fact (71*(3*3) < base) := ⟨by decide⟩

private def walk : List ℤ → F
  | [] => 1
  | n :: ns => discrepancy^n * Y * walk ns

/-- Shifts at adjacent indices telescope, including indices with zero count. -/
private theorem shifted_walk (k : ℤ) (ns : List ℤ) :
    shiftProduct (indexed k ns) = Y^k * walk ns * (Y^(k + ns.length : ℤ))⁻¹ := by
  induction ns generalizing k with
  | nil => simp [indexed,shiftProduct,walk]
  | cons n ns ih =>
    simp only [indexed,shiftProduct,walk,List.length_cons,Nat.cast_add,Nat.cast_one,
      translateD,conj_zpow,ih]
    have hk : k + 1 + (ns.length : ℤ) = k + ((ns.length : ℤ) + 1) := by omega
    rw [hk,zpow_add Y k 1,zpow_one]
    group

private theorem frontier_form :
    (Y⁻¹)^540 * walk frontierCounts * (Y⁻¹)^540 * trialWord = frontierWord := by
  have hi : frontierFactors = indexed (-540) frontierCounts := by decide +kernel
  rw [frontierWord,hi,shifted_walk,CubicBoundary.frontier_signature.1]
  change _ = Y^(-540 : ℤ) * walk frontierCounts * (Y^(540 : ℤ))⁻¹ * trialWord
  rw [zpow_neg]
  simp

private def walkRead : (ns : List ℤ) → RowReading at71 (walk ns)
  | [] => RowReading.one
  | n :: ns =>
    let d := signed (onRow CubicFrontierAction.rd) (onRow CubicFrontierAction.rdi) n
    (d.mul (onRow CubicFrontierAction.ry)).mul (walkRead ns)

private theorem walk_append (xs ys : List ℤ) : walk (xs++ys) = walk xs * walk ys := by
  induction xs with
  | nil => simp [walk]
  | cons n ns ih => simp [walk,ih,mul_assoc]

private def blocks : List (List ℤ) :=
  ((eval% ((List.range 36).map fun i => ((frontierCounts.drop (30*i)).take 30).toArray).toArray).toList).map Array.toList

private theorem flatten_walk (bs : List (List ℤ)) : (bs.map walk).prod = walk bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [walk_append,ih]

private structure Segment where
  word : F
  read : RowReading at71 word

private def back : Segment := ⟨(Y⁻¹)^30,(onRow CubicFrontierAction.ryi).pow 30⟩
private def chunk (ns : List ℤ) : Segment := ⟨walk ns,walkRead ns⟩
private def trial : Segment := ⟨trialWord,onRow CubicFrontierAction.rz⟩
private def stages := List.replicate 18 back ++ blocks.map chunk ++ List.replicate 18 back ++ [trial]
private def spelled (ss : List Segment) := (ss.map Segment.word).prod

private theorem stages_word : spelled stages = frontierWord := by
  have hb : blocks.flatten = frontierCounts := by decide +kernel
  have hp : ((Y⁻¹)^30)^18 = (Y⁻¹)^540 := by rw [← pow_mul]
  unfold spelled stages
  simp only [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
    List.map_map,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  change ((Y⁻¹)^30)^18 * (blocks.map walk).prod * ((Y⁻¹)^30)^18 * trialWord = frontierWord
  rw [flatten_walk,hb,hp,frontier_form]

private def step (u : ℕ) (b : Segment) := b.read.run u

private theorem steps_sound (ss : List Segment) (u : ℕ) :
    row 3 (ss.foldl step u) = (row 3 u) ᵥ* (at71 (spelled ss)).val.mat := by
  induction ss generalizing u with
  | nil => simp [spelled]
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,spelled,List.map_cons,List.prod_cons,map_mul,
      Units.val_mul,mat_mul,← Matrix.vecMul_vecMul]
    rw [step,b.read.sound]

/-- Verify each short segment against its supplied next row. -/
private def checkRows (test : ℕ → Bool) (u : ℕ) : List Segment → List ℕ → Bool
  | [],[] => test u
  | b::bs,v::vs => step u b == v && checkRows test v bs vs
  | _,_ => false

private theorem checked (test : ℕ → Bool) (ss : List Segment) (u : ℕ) (vs : List ℕ)
    (h : checkRows test u ss vs = true) : test (ss.foldl step u) = true := by
  induction ss generalizing u vs with
  | nil =>
    cases vs with
    | nil => exact h
    | cons => simp [checkRows] at h
  | cons b bs ih =>
    cases vs with
    | nil => simp [checkRows] at h
    | cons v vs =>
      simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at h
      simp only [List.foldl_cons,h.1]
      exact ih v vs h.2

private def ltest (v : ℕ) := entry 3 ((onRow CubicFrontierAction.rr).run v) 70 == 1
private def qtest (v : ℕ) := entry 3 v 70 == 0
private def qstart := (onRow CubicFrontierAction.re).run base
private def leftRows : List ℕ := (eval% (stages.scanl step base).tail.toArray).toList
private def rightRows : List ℕ := (eval% (stages.scanl step qstart).tail.toArray).toList

private theorem separate {w : F} (a : RowReading at71 w) (br : RowReading at71 r) (be : RowReading at71 e)
    (left : row 3 (br.run (a.run base)) (70 : Fin 71) = 1)
    (right : row 3 (a.run (be.run base)) (70 : Fin 71) = 0) :
    at71 (w*r*w⁻¹) ≠ at71 e := by
  intro h
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul,← map_mul,← map_mul] at h
  have hl := (a.mul br).sound base
  have hq := (be.mul a).sound base
  rw [h,← hq] at hl
  have eq := congrFun hl (70 : Fin 71)
  change row 3 (br.run (a.run base)) (70 : Fin 71) = row 3 (a.run (be.run base)) (70 : Fin 71) at eq
  rw [left,right] at eq
  exact one_ne_zero eq

private theorem leftValue (v : ℕ) (h : ltest v = true) :
    row 3 ((onRow CubicFrontierAction.rr).run v) (70 : Fin 71) = 1 := by
  unfold ltest at h
  exact congrArg (fun n : ℕ => (n : ZMod 3)) (beq_iff_eq.mp h)

private theorem rightValue (v : ℕ) (h : qtest v = true) : row 3 v (70 : Fin 71) = 0 := by
  unfold qtest at h
  exact congrArg (fun n : ℕ => (n : ZMod 3)) (beq_iff_eq.mp h)

private theorem leftCheck : checkRows ltest base stages leftRows = true := by decide +kernel
private theorem rightCheck : checkRows qtest qstart stages rightRows = true := by decide +kernel

private theorem fails_of_checks (ss : List Segment)
    (hl : ltest (ss.foldl step base) = true) (hq : qtest (ss.foldl step qstart) = true) :
    at71 (spelled ss*r*(spelled ss)⁻¹) ≠ at71 e :=
  separate (show RowReading at71 (spelled ss) from ⟨fun u => ss.foldl step u,steps_sound ss⟩)
    (onRow CubicFrontierAction.rr) (onRow CubicFrontierAction.re)
    (leftValue (ss.foldl step base) hl) (rightValue (ss.foldl step qstart) hq)

/-- The coefficient of t¹ in entry (0,5) of the extension-field matrices. -/
theorem frontier_fails_at_71 : at71 (frontierWord*r*frontierWord⁻¹) ≠ at71 e := by
  exact stages_word ▸ fails_of_checks stages (checked ltest stages base leftRows leftCheck)
    (checked qtest stages qstart rightRows rightCheck)

theorem frontier_fails : CubicTarget.project (frontierWord*r*frontierWord⁻¹) ≠ CubicTarget.project e := by
  intro h
  apply frontier_fails_at_71
  simpa only [CubicFrontierAction.fromQ_project] using congrArg CubicFrontierAction.fromQ h

theorem frontier_fails_after_insertions {c : F} (same : rowProjection cube c = rowProjection cube v) :
    rowProjection (powerCandidate 6*c) (frontierWord*r*frontierWord⁻¹) ≠ rowProjection (powerCandidate 6*c) e :=
  fun hit => frontier_fails (witness_in_quotient same hit)

/-- The signed lift on [-547,546] from the joint 27-action computation, in index order. -/
def radius547Factors : List (ℤ × ℤ) :=
  (eval% (indexed (-547) (CubicBoundary.decodeShiftCounts (include_str "cubic_shift_radius547.txt"))).toArray).toList

def radius547Word : F := shiftProduct radius547Factors * trialWord

theorem radius547_signature : radius547Factors.length = 1094 ∧
    (radius547Factors.filter (fun p => p.2 != 0)).length = 735 ∧ shiftParity radius547Factors = 7 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem radius547_at_180 : at180 (radius547Word*r*radius547Word⁻¹) = at180 e := by
  unfold radius547Word
  exact CubicBoundary.at180_of_parity radius547Factors radius547_signature.2.2

open Lean in
run_cmd do
  for n in [``frontier_fails_at_71,``frontier_fails,``frontier_fails_after_insertions,
      ``radius547_signature,``radius547_at_180] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicFrontier
