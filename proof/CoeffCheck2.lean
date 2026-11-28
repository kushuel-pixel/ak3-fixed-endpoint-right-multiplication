import RawCoefficientLedger
namespace AK3.SSeven.FreeCap.RawChart
open LiteralMirror
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
theorem coeff_check2 (s : Bool) :
    let w := faceWord 2 s
    (List.range w.length).all (coeffRouteCheck w)=true ∧
    (ports w).all (coeffSumCheck w)=true := by
  cases s <;> decide +kernel
#print axioms coeff_check2
end AK3.SSeven.FreeCap.RawChart
