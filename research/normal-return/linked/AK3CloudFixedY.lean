import AK3CloudLinked
import AK3LiftYConjugator

/-! Optional bridge to the fixed-y, j=1 question in the shared cloud kit. -/
namespace AK3.CloudLinked

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks

/-- All exterior exponents are excluded in the cloud kit's original predicate. -/
theorem fixedY_all (i l : ℤ) :
    ¬ AK3.CloudStart.RightMatches (AK3.CloudStart.middle AK3.CrossPrime.Y i l) := by
  rw [right_matches_iff_block, linked_middle, show AK3.CrossPrime.Y = Y from rfl]
  have h := (AK3.Lift.YConjugator.one_mod_three i 1 l (by decide) rfl).2
  simpa only [AK3.Lift.CubicCover.correction, powerCandidate, AK3.Lift.SingleCorrection.dx,
    zpow_ofNat, pow_one, commutatorElement_def] using h

open Lean in
run_cmd do
  let axs ← collectAxioms ``fixedY_all
  unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError m!"Unexpected axiom for fixedY_all: {axs}"

end AK3.CloudLinked
