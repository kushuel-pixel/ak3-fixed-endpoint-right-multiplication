import RawChartCore
namespace AK3.SSeven.FreeCap.RawChart
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem check0 (s : Bool) :
    ((ports (LiteralMirror.faceWord 0 s)).all (portCheck 0 s))=true ∧
    (ports (LiteralMirror.faceWord 0 s)).length=(relator 0).length := by
  cases s <;> decide +kernel
#print axioms check0
end AK3.SSeven.FreeCap.RawChart
