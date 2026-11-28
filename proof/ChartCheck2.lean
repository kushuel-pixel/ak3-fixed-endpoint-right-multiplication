import RawChartCore
namespace AK3.SSeven.FreeCap.RawChart
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem check2 (s : Bool) :
    ((ports (LiteralMirror.faceWord 2 s)).all (portCheck 2 s))=true ∧
    (ports (LiteralMirror.faceWord 2 s)).length=(relator 2).length := by
  cases s <;> decide +kernel
#print axioms check2
end AK3.SSeven.FreeCap.RawChart
