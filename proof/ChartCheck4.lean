import RawChartCore
namespace AK3.SSeven.FreeCap.RawChart
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem check4 (s : Bool) :
    ((ports (LiteralMirror.faceWord 4 s)).all (portCheck 4 s))=true ∧
    (ports (LiteralMirror.faceWord 4 s)).length=(relator 4).length := by
  cases s <;> decide +kernel
#print axioms check4
end AK3.SSeven.FreeCap.RawChart
