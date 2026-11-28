import AK3SSevenHighData

namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem high_0_156_182 :
    (tile 208 156 26 (by decide)).all (plan0.checkAt high0 tiny0)=true := by
  decide +kernel
end AK3.SSeven.Curvature
