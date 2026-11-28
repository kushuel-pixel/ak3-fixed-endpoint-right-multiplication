import RawChartCore
namespace AK3.SSeven.FreeCap.RawChart
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem check3 (s : Bool) :
    ((ports (LiteralMirror.faceWord 3 s)).all (portCheck 3 s))=true ∧
    (ports (LiteralMirror.faceWord 3 s)).length=(relator 3).length := by
  cases s <;> decide +kernel
#print axioms check3
end AK3.SSeven.FreeCap.RawChart
