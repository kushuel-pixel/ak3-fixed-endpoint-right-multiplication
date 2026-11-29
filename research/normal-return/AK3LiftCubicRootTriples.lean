import AK3LiftCubicFrontier
import AK3LiftCubicRadius547Action

/-! Separating the ordered 735-factor word using the constant coefficient. -/
namespace AK3.Lift.CubicRootTriples

open DeepReturn MiddleWord RowBlocks CubicTarget CubicConjugators CubicTrial
open CubicBoundary (indexed decodeShiftCounts)
open CubicFrontier (radius547Word radius547Factors)
open CubicPathScan
open CubicRadius547Action (certificate)

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private abbrev rep := CubicPathTable.action certificate
private def readers : Readers rep :=
  ⟨CubicPathTable.rd certificate,CubicPathTable.rdi certificate,CubicPathTable.ry certificate,
   CubicPathTable.ryi certificate,CubicPathTable.rz certificate,CubicPathTable.rr certificate,CubicPathTable.re certificate⟩

private def counts : List ℤ :=
  (eval% (decodeShiftCounts (include_str "cubic_shift_radius547.txt")).toArray).toList
private def blocks : List (List ℤ) :=
  ((eval% ((List.range 37).map fun i => ((counts.drop (30*i)).take 30).toArray).toArray).toList).map Array.toList
private def ss := stages readers 547 blocks

private theorem word_eq : spelled ss = radius547Word := by
  have hi : indexed (-547) counts = radius547Factors := by decide +kernel
  exact (stages_word readers 547 blocks counts (by decide +kernel) (by decide +kernel)).trans
    (congrArg (fun fs => shiftProduct fs * trialWord) hi)

private def leftRows : List ℕ := (eval% (ss.scanl step 1).tail.toArray).toList
private def rightRows : List ℕ := (eval% (ss.scanl step (qstart readers 1)).tail.toArray).toList
private theorem leftCheck : checkRows (ltest readers 2) 1 ss leftRows = true := by decide +kernel
private theorem rightCheck : checkRows (qtest 1) (qstart readers 1) ss rightRows = true := by decide +kernel

theorem radius547_fails_at_71 :
    CubicPathTable.action certificate (radius547Word*r*radius547Word⁻¹) ≠ CubicPathTable.action certificate e := by
  exact word_eq ▸ fails readers ss 1 2 1 leftRows rightRows (by decide) leftCheck rightCheck

theorem radius547_fails :
    CubicTarget.project (radius547Word*r*radius547Word⁻¹) ≠ CubicTarget.project e := by
  intro h
  exact radius547_fails_at_71 (congrArg (CubicPathTable.fromQ certificate) h)

theorem radius547_fails_after_insertions {c : F} (same : rowProjection cube c = rowProjection cube v) :
    rowProjection (powerCandidate 6*c) (radius547Word*r*radius547Word⁻¹) ≠ rowProjection (powerCandidate 6*c) e :=
  fun hit => radius547_fails (witness_in_quotient same hit)


/-- The unique centered coefficient vector modulo three for the 211 actions,
with its signed lift to the 180-point parity class. -/
def radius3067Factors : List (ℤ × ℤ) :=
  (eval% (indexed (-3067) (decodeShiftCounts (include_str "cubic_shift_radius3067.txt"))).toArray).toList
def radius3067Word : F := shiftProduct radius3067Factors * trialWord

theorem radius3067_signature : radius3067Factors.length = 6135 ∧
    (radius3067Factors.filter (fun p => p.2 != 0)).length = 4092 ∧ shiftParity radius3067Factors = 7 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem radius3067_at_180 : at180 (radius3067Word*r*radius3067Word⁻¹) = at180 e :=
  CubicBoundary.at180_of_parity radius3067Factors radius3067_signature.2.2

open Lean in
run_cmd do
  for n in [``radius547_fails_at_71,``radius547_fails,``radius547_fails_after_insertions,
      ``radius3067_signature,``radius3067_at_180] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicRootTriples
