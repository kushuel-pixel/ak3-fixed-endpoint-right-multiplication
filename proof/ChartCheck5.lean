import RawChartCore
namespace AK3.SSeven.FreeCap.RawChart
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem check5 (s : Bool) :
    ((ports (LiteralMirror.faceWord 5 s)).all (portCheck 5 s))=true ∧
    (ports (LiteralMirror.faceWord 5 s)).length=(relator 5).length := by
  cases s <;> decide +kernel
#print axioms check5
end AK3.SSeven.FreeCap.RawChart
