import AK3SSevenReplay0T3
import AK3SSevenReplay3T6
import AK3SSevenReplay6T9
import AK3SSevenHot45T47
import AK3SSevenHot47T49
import AK3SSevenHot49T51
import AK3SSevenHot51T53
import AK3SSevenHot53T55
import AK3SSevenHot55T57
import AK3SSevenHot57T59
import AK3SSevenHot59T61
import AK3SSevenHot61T62
namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem backward_concat : backwardMoves = reverse0++reverse1++reverse2++reverse3++reverse4++reverse5++reverse6++reverse7++reverse8++hotReverse45++hotReverse46++hotReverse47++hotReverse48++hotReverse49++hotReverse50++hotReverse51++hotReverse52++hotReverse53++hotReverse54++hotReverse55++hotReverse56++hotReverse57++hotReverse58++hotReverse59++hotReverse60++hotReverse61 := by decide +kernel
theorem backward_exact : wordRun backwardMoves targetPair=inputPair := by
  rw [backward_concat]
  simp only [raw_append,reverse_exact0,reverse_exact1,reverse_exact2,reverse_exact3,reverse_exact4,reverse_exact5,reverse_exact6,reverse_exact7,reverse_exact8,hot_rev45,hot_rev46,hot_rev47,hot_rev48,hot_rev49,hot_rev50,hot_rev51,hot_rev52,hot_rev53,hot_rev54,hot_rev55,hot_rev56,hot_rev57,hot_rev58,hot_rev59,hot_rev60,hot_rev61]

theorem forward_concat : forwardMoves = hotForward61++hotForward60++hotForward59++hotForward58++hotForward57++hotForward56++hotForward55++hotForward54++hotForward53++hotForward52++hotForward51++hotForward50++hotForward49++hotForward48++hotForward47++hotForward46++hotForward45++forward8++forward7++forward6++forward5++forward4++forward3++forward2++forward1++forward0 := by decide +kernel
theorem forward_exact : wordRun forwardMoves inputPair=targetPair := by
  rw [forward_concat]
  simp only [raw_append,hot_fwd61,hot_fwd60,hot_fwd59,hot_fwd58,hot_fwd57,hot_fwd56,hot_fwd55,hot_fwd54,hot_fwd53,hot_fwd52,hot_fwd51,hot_fwd50,hot_fwd49,hot_fwd48,hot_fwd47,hot_fwd46,hot_fwd45,forward_exact8,forward_exact7,forward_exact6,forward_exact5,forward_exact4,forward_exact3,forward_exact2,forward_exact1,forward_exact0]
open Lean in
run_cmd do
  for n in [``backward_exact,``forward_exact] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
