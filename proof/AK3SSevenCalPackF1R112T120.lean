import AK3SSevenCurvCalPacked
namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem calTape_1_112_120 : (tile 208 112 8 (by decide)).all (tapeCheck suppliedTape1 flipIndex1 high1)=true := by decide +kernel
theorem calPair_1_112_120 : (tile 208 112 8 (by decide)).all
    (fun i=>(List.finRange 208).all (matrixCheck suppliedTape1 flipIndex1 high1 matrix1 i))=true := by decide +kernel
end AK3.SSeven.Curvature
