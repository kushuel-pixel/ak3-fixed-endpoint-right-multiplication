import AK3SSevenCurvCalPacked
namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
theorem calTape_0_96_104 : (tile 208 96 8 (by decide)).all (tapeCheck suppliedTape0 flipIndex0 high0)=true := by decide +kernel
theorem calPair_0_96_104 : (tile 208 96 8 (by decide)).all
    (fun i=>(List.finRange 208).all (matrixCheck suppliedTape0 flipIndex0 high0 matrix0 i))=true := by decide +kernel
end AK3.SSeven.Curvature
