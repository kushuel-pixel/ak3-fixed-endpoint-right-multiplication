import AK3SSevenFiveTiny

namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem small_0_20_30 : (tile 38 20 10 (by decide)).all (safe5At tiny0 tinyBound0)=true := by decide +kernel
end AK3.SSeven.Curvature
