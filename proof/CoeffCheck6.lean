import RawCoefficientLedger
namespace AK3.SSeven.FreeCap.RawChart
open LiteralMirror
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
theorem coeff_check6 (s : Bool) :
    let w := faceWord 6 s
    (List.range w.length).all (coeffRouteCheck w)=true ∧
    (ports w).all (coeffSumCheck w)=true := by
  cases s <;> decide +kernel
#print axioms coeff_check6
end AK3.SSeven.FreeCap.RawChart
