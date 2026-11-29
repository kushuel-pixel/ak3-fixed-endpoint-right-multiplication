import AK3LiftCubicFrontierAction
import AK3LiftCubicPathScan

/-! The ordered 721-factor word fails in the fixed quotient. -/
namespace AK3.Lift.CubicFrontier

open DeepReturn MiddleWord RowBlocks CubicTarget CubicConjugators CubicTrial PackedMatrix
open CubicBoundary (frontierWord frontierFactors frontierCounts indexed)
open CubicFrontierAction (at71)
open CubicPathScan

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private def readers : Readers at71 :=
  ⟨CubicFrontierAction.rd,CubicFrontierAction.rdi,CubicFrontierAction.ry,CubicFrontierAction.ryi,
    CubicFrontierAction.rz,CubicFrontierAction.rr,CubicFrontierAction.re⟩

private def blocks : List (List ℤ) :=
  ((eval% ((List.range 36).map fun i => ((frontierCounts.drop (30*i)).take 30).toArray).toArray).toList).map Array.toList

private def ss := stages readers 540 blocks
private theorem word_eq : spelled ss = frontierWord := by
  have hi : indexed (-540) frontierCounts = frontierFactors := by decide +kernel
  exact (stages_word readers 540 blocks frontierCounts (by decide +kernel) CubicBoundary.frontier_signature.1).trans
    (congrArg (fun fs => shiftProduct fs * trialWord) hi)

private def leftRows : List ℕ := (eval% (ss.scanl step base).tail.toArray).toList
private def rightRows : List ℕ := (eval% (ss.scanl step (qstart readers base)).tail.toArray).toList
private theorem leftCheck : checkRows (ltest readers 1) base ss leftRows = true := by decide +kernel
private theorem rightCheck : checkRows (qtest 0) (qstart readers base) ss rightRows = true := by decide +kernel

/-- The coefficient of t¹ in entry (0,5) of the extension-field matrices. -/
theorem frontier_fails_at_71 : at71 (frontierWord*r*frontierWord⁻¹) ≠ at71 e := by
  exact word_eq ▸ fails readers ss base 1 0 leftRows rightRows (by decide) leftCheck rightCheck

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
