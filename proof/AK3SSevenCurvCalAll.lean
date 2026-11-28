import AK3SSevenCurvCalBind
import AK3SSevenCalPackF0R0T8
import AK3SSevenCalPackF0R8T16
import AK3SSevenCalPackF0R16T24
import AK3SSevenCalPackF0R24T32
import AK3SSevenCalPackF0R32T40
import AK3SSevenCalPackF0R40T48
import AK3SSevenCalPackF0R48T56
import AK3SSevenCalPackF0R56T64
import AK3SSevenCalPackF0R64T72
import AK3SSevenCalPackF0R72T80
import AK3SSevenCalPackF0R80T88
import AK3SSevenCalPackF0R88T96
import AK3SSevenCalPackF0R96T104
import AK3SSevenCalPackF0R104T112
import AK3SSevenCalPackF0R112T120
import AK3SSevenCalPackF0R120T128
import AK3SSevenCalPackF0R128T136
import AK3SSevenCalPackF0R136T144
import AK3SSevenCalPackF0R144T152
import AK3SSevenCalPackF0R152T160
import AK3SSevenCalPackF0R160T168
import AK3SSevenCalPackF0R168T176
import AK3SSevenCalPackF0R176T184
import AK3SSevenCalPackF0R184T186
import AK3SSevenCalPackF0R186T188
import AK3SSevenCalPackF0R188T192
import AK3SSevenCalPackF0R192T200
import AK3SSevenCalPackF0R200T208
import AK3SSevenCalPackF1R0T8
import AK3SSevenCalPackF1R8T16
import AK3SSevenCalPackF1R16T20
import AK3SSevenCalPackF1R20T24
import AK3SSevenCalPackF1R24T32
import AK3SSevenCalPackF1R32T40
import AK3SSevenCalPackF1R40T48
import AK3SSevenCalPackF1R48T56
import AK3SSevenCalPackF1R56T64
import AK3SSevenCalPackF1R64T72
import AK3SSevenCalPackF1R72T80
import AK3SSevenCalPackF1R80T88
import AK3SSevenCalPackF1R88T96
import AK3SSevenCalPackF1R96T104
import AK3SSevenCalPackF1R104T112
import AK3SSevenCalPackF1R112T120
import AK3SSevenCalPackF1R120T128
import AK3SSevenCalPackF1R128T136
import AK3SSevenCalPackF1R136T144
import AK3SSevenCalPackF1R144T152
import AK3SSevenCalPackF1R152T160
import AK3SSevenCalPackF1R160T168
import AK3SSevenCalPackF1R168T176
import AK3SSevenCalPackF1R176T184
import AK3SSevenCalPackF1R184T192
import AK3SSevenCalPackF1R192T200
import AK3SSevenCalPackF1R200T208
namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem coverTiles0 : List.finRange 208=(tile 208 0 8 (by decide) ++ tile 208 8 8 (by decide) ++ tile 208 16 8 (by decide) ++ tile 208 24 8 (by decide) ++ tile 208 32 8 (by decide) ++ tile 208 40 8 (by decide) ++ tile 208 48 8 (by decide) ++ tile 208 56 8 (by decide) ++ tile 208 64 8 (by decide) ++ tile 208 72 8 (by decide) ++ tile 208 80 8 (by decide) ++ tile 208 88 8 (by decide) ++ tile 208 96 8 (by decide) ++ tile 208 104 8 (by decide) ++ tile 208 112 8 (by decide) ++ tile 208 120 8 (by decide) ++ tile 208 128 8 (by decide) ++ tile 208 136 8 (by decide) ++ tile 208 144 8 (by decide) ++ tile 208 152 8 (by decide) ++ tile 208 160 8 (by decide) ++ tile 208 168 8 (by decide) ++ tile 208 176 8 (by decide) ++ tile 208 184 2 (by decide) ++ tile 208 186 2 (by decide) ++ tile 208 188 4 (by decide) ++ tile 208 192 8 (by decide) ++ tile 208 200 8 (by decide)) := by decide +kernel

theorem exactCornerDomain0 :
    allSupported 0=(List.finRange 208).map (fun j => (suppliedTape0 j).corner) := by
  decide +kernel

theorem corner_index0 (a : Corner) (h : supportedCorner a) (p : factorAt a=some 0) :
    ∃ j, (suppliedTape0 j).corner=a := by
  have m := mem_allSupported 0 a h p
  rw [exactCornerDomain0] at m
  obtain ⟨j,_,e⟩ := List.mem_map.mp m
  exact ⟨j,e⟩

theorem tapeOK0 (j : Fin 208) : tapeCheck suppliedTape0 flipIndex0 high0 j=true := by
  have H : (List.finRange 208).all (tapeCheck suppliedTape0 flipIndex0 high0)=true := by
    conv_lhs => arg 1; rw [coverTiles0]
    simp only [List.all_append,calTape_0_0_8,calTape_0_8_16,calTape_0_16_24,calTape_0_24_32,calTape_0_32_40,calTape_0_40_48,calTape_0_48_56,calTape_0_56_64,calTape_0_64_72,calTape_0_72_80,calTape_0_80_88,calTape_0_88_96,calTape_0_96_104,calTape_0_104_112,calTape_0_112_120,calTape_0_120_128,calTape_0_128_136,calTape_0_136_144,calTape_0_144_152,calTape_0_152_160,calTape_0_160_168,calTape_0_168_176,calTape_0_176_184,calTape_0_184_186,calTape_0_186_188,calTape_0_188_192,calTape_0_192_200,calTape_0_200_208,Bool.true_and]
  exact List.all_eq_true.mp H j (List.mem_finRange j)

theorem pairOK0 (j k : Fin 208) : matrixCheck suppliedTape0 flipIndex0 high0 matrix0 j k=true := by
  have H : (List.finRange 208).all
      (fun i=>(List.finRange 208).all (matrixCheck suppliedTape0 flipIndex0 high0 matrix0 i))=true := by
    conv_lhs => arg 1; rw [coverTiles0]
    simp only [List.all_append,calPair_0_0_8,calPair_0_8_16,calPair_0_16_24,calPair_0_24_32,calPair_0_32_40,calPair_0_40_48,calPair_0_48_56,calPair_0_56_64,calPair_0_64_72,calPair_0_72_80,calPair_0_80_88,calPair_0_88_96,calPair_0_96_104,calPair_0_104_112,calPair_0_112_120,calPair_0_120_128,calPair_0_128_136,calPair_0_136_144,calPair_0_144_152,calPair_0_152_160,calPair_0_160_168,calPair_0_168_176,calPair_0_176_184,calPair_0_184_186,calPair_0_186_188,calPair_0_188_192,calPair_0_192_200,calPair_0_200_208,Bool.true_and]
  exact List.all_eq_true.mp (List.all_eq_true.mp H j (List.mem_finRange j)) k (List.mem_finRange k)

theorem all_pairs_calibrated0 (j k : Fin 208) :
    let a := (suppliedTape0 j).corner
    let b := (suppliedTape0 k).corner
    a=reverseRay b ∨ (fullTurn a b=false ∧ ∃ m≤(6642:ℤ),
      (∀ n∈lengths a b, ∃ w, weightAt a b n=some w ∧ w≤m) ∧
      (3432<m → (k,m)∈high0.arcs j)) :=
  scanCheck_sound _ _ _ _ _ (tapeOK0 _) (tapeOK0 _) (tapeOK0 _)
    (matrixCheck_sound _ _ _ _ _ _ (pairOK0 j k)).1

theorem residue_correct0 (j : Fin 208) :
    (high0.residue j).val=(turnPower (suppliedTape0 j).corner 0 % 5).toNat := by
  have H := tapeOK0 j
  simp only [tapeCheck,Bool.and_eq_true,decide_eq_true_eq] at H
  exact H.2

theorem actual_pair_bound0 (a b : Corner) (ha : supportedCorner a) (hb : supportedCorner b)
    (pa : factorAt a=some 0) (pb : factorAt b=some 0) :
    a=reverseRay b ∨ (fullTurn a b=false ∧
      ∀ n∈lengths a b, ∃ w, weightAt a b n=some w ∧ w≤6642) := by
  obtain ⟨j,hj⟩ := corner_index0 a ha pa
  obtain ⟨k,hk⟩ := corner_index0 b hb pb
  have Q := all_pairs_calibrated0 j k
  dsimp only at Q
  rw [hj,hk] at Q
  rcases Q with e|⟨F,m,U,W,_⟩
  · exact Or.inl e
  · exact Or.inr ⟨F,fun n h => by
      obtain ⟨w,E,L⟩ := W n h
      exact ⟨w,E,L.trans U⟩⟩

theorem maximum_attained0 : ∃ j k, matrix0 j k=some 6642 := by
  exact ⟨55,67,by decide +kernel⟩

theorem five_from_endpoint_rays0 (G : TurnGraph (Fin 208)) (C : FiveCycle G)
    (ph : G.residue=high0.residue)
    (arc : ∀ j k w, (k,w)∈G.arcs j →
      ∃ n, n∈lengths (suppliedTape0 j).corner (suppliedTape0 k).corner ∧
           weightAt (suppliedTape0 j).corner (suppliedTape0 k).corner n=some w) :
    C.total≤30000 := by
  let H := calibratedCapDom suppliedTape0 flipIndex0 G high0 matrix0 tapeOK0 pairOK0 arc
  exact degree_five_from_dominance0 G ph H.1 H.2 C

private theorem coverTiles1 : List.finRange 208=(tile 208 0 8 (by decide) ++ tile 208 8 8 (by decide) ++ tile 208 16 4 (by decide) ++ tile 208 20 4 (by decide) ++ tile 208 24 8 (by decide) ++ tile 208 32 8 (by decide) ++ tile 208 40 8 (by decide) ++ tile 208 48 8 (by decide) ++ tile 208 56 8 (by decide) ++ tile 208 64 8 (by decide) ++ tile 208 72 8 (by decide) ++ tile 208 80 8 (by decide) ++ tile 208 88 8 (by decide) ++ tile 208 96 8 (by decide) ++ tile 208 104 8 (by decide) ++ tile 208 112 8 (by decide) ++ tile 208 120 8 (by decide) ++ tile 208 128 8 (by decide) ++ tile 208 136 8 (by decide) ++ tile 208 144 8 (by decide) ++ tile 208 152 8 (by decide) ++ tile 208 160 8 (by decide) ++ tile 208 168 8 (by decide) ++ tile 208 176 8 (by decide) ++ tile 208 184 8 (by decide) ++ tile 208 192 8 (by decide) ++ tile 208 200 8 (by decide)) := by decide +kernel

theorem exactCornerDomain1 :
    allSupported 1=(List.finRange 208).map (fun j => (suppliedTape1 j).corner) := by
  decide +kernel

theorem corner_index1 (a : Corner) (h : supportedCorner a) (p : factorAt a=some 1) :
    ∃ j, (suppliedTape1 j).corner=a := by
  have m := mem_allSupported 1 a h p
  rw [exactCornerDomain1] at m
  obtain ⟨j,_,e⟩ := List.mem_map.mp m
  exact ⟨j,e⟩

theorem tapeOK1 (j : Fin 208) : tapeCheck suppliedTape1 flipIndex1 high1 j=true := by
  have H : (List.finRange 208).all (tapeCheck suppliedTape1 flipIndex1 high1)=true := by
    conv_lhs => arg 1; rw [coverTiles1]
    simp only [List.all_append,calTape_1_0_8,calTape_1_8_16,calTape_1_16_20,calTape_1_20_24,calTape_1_24_32,calTape_1_32_40,calTape_1_40_48,calTape_1_48_56,calTape_1_56_64,calTape_1_64_72,calTape_1_72_80,calTape_1_80_88,calTape_1_88_96,calTape_1_96_104,calTape_1_104_112,calTape_1_112_120,calTape_1_120_128,calTape_1_128_136,calTape_1_136_144,calTape_1_144_152,calTape_1_152_160,calTape_1_160_168,calTape_1_168_176,calTape_1_176_184,calTape_1_184_192,calTape_1_192_200,calTape_1_200_208,Bool.true_and]
  exact List.all_eq_true.mp H j (List.mem_finRange j)

theorem pairOK1 (j k : Fin 208) : matrixCheck suppliedTape1 flipIndex1 high1 matrix1 j k=true := by
  have H : (List.finRange 208).all
      (fun i=>(List.finRange 208).all (matrixCheck suppliedTape1 flipIndex1 high1 matrix1 i))=true := by
    conv_lhs => arg 1; rw [coverTiles1]
    simp only [List.all_append,calPair_1_0_8,calPair_1_8_16,calPair_1_16_20,calPair_1_20_24,calPair_1_24_32,calPair_1_32_40,calPair_1_40_48,calPair_1_48_56,calPair_1_56_64,calPair_1_64_72,calPair_1_72_80,calPair_1_80_88,calPair_1_88_96,calPair_1_96_104,calPair_1_104_112,calPair_1_112_120,calPair_1_120_128,calPair_1_128_136,calPair_1_136_144,calPair_1_144_152,calPair_1_152_160,calPair_1_160_168,calPair_1_168_176,calPair_1_176_184,calPair_1_184_192,calPair_1_192_200,calPair_1_200_208,Bool.true_and]
  exact List.all_eq_true.mp (List.all_eq_true.mp H j (List.mem_finRange j)) k (List.mem_finRange k)

theorem all_pairs_calibrated1 (j k : Fin 208) :
    let a := (suppliedTape1 j).corner
    let b := (suppliedTape1 k).corner
    a=reverseRay b ∨ (fullTurn a b=false ∧ ∃ m≤(6642:ℤ),
      (∀ n∈lengths a b, ∃ w, weightAt a b n=some w ∧ w≤m) ∧
      (3432<m → (k,m)∈high1.arcs j)) :=
  scanCheck_sound _ _ _ _ _ (tapeOK1 _) (tapeOK1 _) (tapeOK1 _)
    (matrixCheck_sound _ _ _ _ _ _ (pairOK1 j k)).1

theorem residue_correct1 (j : Fin 208) :
    (high1.residue j).val=(turnPower (suppliedTape1 j).corner 0 % 5).toNat := by
  have H := tapeOK1 j
  simp only [tapeCheck,Bool.and_eq_true,decide_eq_true_eq] at H
  exact H.2

theorem actual_pair_bound1 (a b : Corner) (ha : supportedCorner a) (hb : supportedCorner b)
    (pa : factorAt a=some 1) (pb : factorAt b=some 1) :
    a=reverseRay b ∨ (fullTurn a b=false ∧
      ∀ n∈lengths a b, ∃ w, weightAt a b n=some w ∧ w≤6642) := by
  obtain ⟨j,hj⟩ := corner_index1 a ha pa
  obtain ⟨k,hk⟩ := corner_index1 b hb pb
  have Q := all_pairs_calibrated1 j k
  dsimp only at Q
  rw [hj,hk] at Q
  rcases Q with e|⟨F,m,U,W,_⟩
  · exact Or.inl e
  · exact Or.inr ⟨F,fun n h => by
      obtain ⟨w,E,L⟩ := W n h
      exact ⟨w,E,L.trans U⟩⟩

theorem maximum_attained1 : ∃ j k, matrix1 j k=some 6642 := by
  exact ⟨55,65,by decide +kernel⟩

theorem five_from_endpoint_rays1 (G : TurnGraph (Fin 208)) (C : FiveCycle G)
    (ph : G.residue=high1.residue)
    (arc : ∀ j k w, (k,w)∈G.arcs j →
      ∃ n, n∈lengths (suppliedTape1 j).corner (suppliedTape1 k).corner ∧
           weightAt (suppliedTape1 j).corner (suppliedTape1 k).corner n=some w) :
    C.total≤30000 := by
  let H := calibratedCapDom suppliedTape1 flipIndex1 G high1 matrix1 tapeOK1 pairOK1 arc
  exact degree_five_from_dominance1 G ph H.1 H.2 C
end AK3.SSeven.Curvature
