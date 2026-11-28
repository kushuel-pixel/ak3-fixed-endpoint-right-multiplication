import AK3SSevenHighData

namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem high_1_156_182 :
    (tile 208 156 26 (by decide)).all (plan1.checkAt high1 tiny1)=true := by
  decide +kernel
end AK3.SSeven.Curvature
