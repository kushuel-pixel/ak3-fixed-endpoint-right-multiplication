import AK3SSevenFiveTiny

namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem small_0_30_38 : (tile 38 30 8 (by decide)).all (safe5At tiny0 tinyBound0)=true := by decide +kernel
end AK3.SSeven.Curvature
