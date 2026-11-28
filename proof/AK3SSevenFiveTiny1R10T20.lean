import AK3SSevenFiveTiny

namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem small_1_10_20 : (tile 58 10 10 (by decide)).all (safe5At tiny1 tinyBound1)=true := by decide +kernel
end AK3.SSeven.Curvature
