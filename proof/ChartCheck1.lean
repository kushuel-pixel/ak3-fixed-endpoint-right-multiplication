import RawChartCore
namespace AK3.SSeven.FreeCap.RawChart
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem check1 (s : Bool) :
    ((ports (LiteralMirror.faceWord 1 s)).all (portCheck 1 s))=true ∧
    (ports (LiteralMirror.faceWord 1 s)).length=(relator 1).length := by
  cases s <;> decide +kernel
#print axioms check1
end AK3.SSeven.FreeCap.RawChart
