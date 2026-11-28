import RawChartCore
namespace AK3.SSeven.FreeCap.RawChart
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem check6 (s : Bool) :
    ((ports (LiteralMirror.faceWord 6 s)).all (portCheck 6 s))=true ∧
    (ports (LiteralMirror.faceWord 6 s)).length=(relator 6).length := by
  cases s <;> decide +kernel
#print axioms check6
end AK3.SSeven.FreeCap.RawChart
