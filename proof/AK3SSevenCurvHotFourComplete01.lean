import AK3SSevenCurvCalAudit
import AK3SSevenHotFourSlices0R0T6
import AK3SSevenHotFourSlices0R6T12
import AK3SSevenHotFourSlices0R12T18
import AK3SSevenHotFourSlices0R18T24
import AK3SSevenHotFourSlices0R24T30
import AK3SSevenHotFourSlices0R30T33
import AK3SSevenHotFourSlices0R33T34
import AK3SSevenHotFourSlices0R34T35
import AK3SSevenHotFourSlices0R35T39
import AK3SSevenHotFourSlices0R39T40
import AK3SSevenHotFourSlices0R40T42
import AK3SSevenHotFourSlices0R42T43
import AK3SSevenHotFourSlices0R43T44
import AK3SSevenHotFourSlices0R44T45
import AK3SSevenHotFourSlices0R45T47
import AK3SSevenHotFourSlices0R47T51
import AK3SSevenHotFourSlices0R51T52
import AK3SSevenHotFourSlices0R52T53
import AK3SSevenHotFourSlices0R53T54
import AK3SSevenHotFourSlices0R54T62
import AK3SSevenHotFourSlices0R62T64
import AK3SSevenHotFourSlices0R64T65
import AK3SSevenHotFourSlices0R65T70
import AK3SSevenHotFourSlices0R70T72
import AK3SSevenHotFourSlices0R72T79
import AK3SSevenHotFourSlices0R79T81
import AK3SSevenHotFourSlices0R81T85
import AK3SSevenHotFourSlices0R85T86
import AK3SSevenHotFourSlices0R86T87
import AK3SSevenHotFourSlices0R87T88
import AK3SSevenHotFourSlices0R88T89
import AK3SSevenHotFourSlices0R89T90
import AK3SSevenHotFourSlices0R90T92
import AK3SSevenHotFourSlices0R92T93
import AK3SSevenHotFourSlices0R93T100
import AK3SSevenHotFourSlices0R100T103
import AK3SSevenHotFourSlices0R103T104
import AK3SSevenHotFourSlices0R104T107
import AK3SSevenHotFourSlices0R107T108
import AK3SSevenHotFourSlices0R108T112
import AK3SSevenHotFourSlices0R112T113
import AK3SSevenHotFourSlices0R113T115
import AK3SSevenHotFourSlices0R115T120
import AK3SSevenHotFourSlices0R120T125
import AK3SSevenHotFourSlices0R125T127
import AK3SSevenHotFourSlices0R127T129
import AK3SSevenHotFourSlices0R129T132
import AK3SSevenHotFourSlices0R132T139
import AK3SSevenHotFourSlices0R139T147
import AK3SSevenHotFourSlices0R147T155
import AK3SSevenHotFourSlices0R155T160
import AK3SSevenHotFourSlices1R0T1
import AK3SSevenHotFourSlices1R1T4
import AK3SSevenHotFourSlices1R4T6
import AK3SSevenHotFourSlices1R6T7
import AK3SSevenHotFourSlices1R7T9
import AK3SSevenHotFourSlices1R9T19
import AK3SSevenHotFourSlices1R19T22
import AK3SSevenHotFourSlices1R22T25
import AK3SSevenHotFourSlices1R25T26
import AK3SSevenHotFourSlices1R26T27
import AK3SSevenHotFourSlices1R27T30
import AK3SSevenHotFourSlices1R30T31
import AK3SSevenHotFourSlices1R31T32
import AK3SSevenHotFourSlices1R32T34
import AK3SSevenHotFourSlices1R34T35
import AK3SSevenHotFourSlices1R35T36
import AK3SSevenHotFourSlices1R36T37
import AK3SSevenHotFourSlices1R37T43
import AK3SSevenHotFourSlices1R43T44
import AK3SSevenHotFourSlices1R44T45
import AK3SSevenHotFourSlices1R45T52
import AK3SSevenHotFourSlices1R52T57
import AK3SSevenHotFourSlices1R57T58
import AK3SSevenHotFourSlices1R58T65
import AK3SSevenHotFourSlices1R65T68
import AK3SSevenHotFourSlices1R68T70
import AK3SSevenHotFourSlices1R70T71
import AK3SSevenHotFourSlices1R71T72
import AK3SSevenHotFourSlices1R72T73
import AK3SSevenHotFourSlices1R73T74
import AK3SSevenHotFourSlices1R74T77
import AK3SSevenHotFourSlices1R77T79
import AK3SSevenHotFourSlices1R79T80
import AK3SSevenHotFourSlices1R80T85
import AK3SSevenHotFourSlices1R85T93
import AK3SSevenHotFourSlices1R93T100
import AK3SSevenHotFourSlices1R100T105
import AK3SSevenHotFourSlices1R105T109
import AK3SSevenHotFourSlices1R109T110
import AK3SSevenHotFourSlices1R110T111
import AK3SSevenHotFourSlices1R111T119
import AK3SSevenHotFourSlices1R119T127
import AK3SSevenHotFourSlices1R127T136
import AK3SSevenHotFourSlices1R136T139
import AK3SSevenHotFourSlices1R139T140
import AK3SSevenHotFourSlices1R140T142
import AK3SSevenHotFourSlices1R142T143
import AK3SSevenHotFourSlices1R143T146
namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem joins_four {M : VC→VC→Option Int} {G : TurnGraph VC}
    {A B : List Hot4Edge} (H₁ : ∀ p∈A, SliceFour M G p) (H₂ : ∀ p∈B, SliceFour M G p) :
    ∀ p∈A++B, SliceFour M G p := by
  intro p H
  rcases List.mem_append.mp H with E|E
  · exact H₁ p E
  · exact H₂ p E

def suppliedHeavy4_0 : List Hot4Edge :=
  checked4_0_0_6 ++ (checked4_0_6_12 ++ (checked4_0_12_18 ++ (checked4_0_18_24 ++ (checked4_0_24_30 ++ (checked4_0_30_33 ++ (checked4_0_33_34 ++ (checked4_0_34_35 ++ (checked4_0_35_39 ++ (checked4_0_39_40 ++ (checked4_0_40_42 ++ (checked4_0_42_43 ++ (checked4_0_43_44 ++ (checked4_0_44_45 ++ (checked4_0_45_47 ++ (checked4_0_47_51 ++ (checked4_0_51_52 ++ (checked4_0_52_53 ++ (checked4_0_53_54 ++ (checked4_0_54_62 ++ (checked4_0_62_64 ++ (checked4_0_64_65 ++ (checked4_0_65_70 ++ (checked4_0_70_72 ++ (checked4_0_72_79 ++ (checked4_0_79_81 ++ (checked4_0_81_85 ++ (checked4_0_85_86 ++ (checked4_0_86_87 ++ (checked4_0_87_88 ++ (checked4_0_88_89 ++ (checked4_0_89_90 ++ (checked4_0_90_92 ++ (checked4_0_92_93 ++ (checked4_0_93_100 ++ (checked4_0_100_103 ++ (checked4_0_103_104 ++ (checked4_0_104_107 ++ (checked4_0_107_108 ++ (checked4_0_108_112 ++ (checked4_0_112_113 ++ (checked4_0_113_115 ++ (checked4_0_115_120 ++ (checked4_0_120_125 ++ (checked4_0_125_127 ++ (checked4_0_127_129 ++ (checked4_0_129_132 ++ (checked4_0_132_139 ++ (checked4_0_139_147 ++ (checked4_0_147_155 ++ (checked4_0_155_160))))))))))))))))))))))))))))))))))))))))))))))))))

theorem exact_heavy_starts4_0 : heavyStarts high0=suppliedHeavy4_0 := by
  decide +kernel

theorem heavy_starts_count4_0 : (heavyStarts high0).length=160 := by
  rw [exact_heavy_starts4_0]
  decide +kernel

theorem all_heavy_slices4_0 (p : Hot4Edge) (h : p∈heavyStarts high0) :
    SliceFour matrix0 high0 p := by
  rw [exact_heavy_starts4_0] at h
  exact (joins_four checked_all4_0_0_6 (joins_four checked_all4_0_6_12 (joins_four checked_all4_0_12_18 (joins_four checked_all4_0_18_24 (joins_four checked_all4_0_24_30 (joins_four checked_all4_0_30_33 (joins_four checked_all4_0_33_34 (joins_four checked_all4_0_34_35 (joins_four checked_all4_0_35_39 (joins_four checked_all4_0_39_40 (joins_four checked_all4_0_40_42 (joins_four checked_all4_0_42_43 (joins_four checked_all4_0_43_44 (joins_four checked_all4_0_44_45 (joins_four checked_all4_0_45_47 (joins_four checked_all4_0_47_51 (joins_four checked_all4_0_51_52 (joins_four checked_all4_0_52_53 (joins_four checked_all4_0_53_54 (joins_four checked_all4_0_54_62 (joins_four checked_all4_0_62_64 (joins_four checked_all4_0_64_65 (joins_four checked_all4_0_65_70 (joins_four checked_all4_0_70_72 (joins_four checked_all4_0_72_79 (joins_four checked_all4_0_79_81 (joins_four checked_all4_0_81_85 (joins_four checked_all4_0_85_86 (joins_four checked_all4_0_86_87 (joins_four checked_all4_0_87_88 (joins_four checked_all4_0_88_89 (joins_four checked_all4_0_89_90 (joins_four checked_all4_0_90_92 (joins_four checked_all4_0_92_93 (joins_four checked_all4_0_93_100 (joins_four checked_all4_0_100_103 (joins_four checked_all4_0_103_104 (joins_four checked_all4_0_104_107 (joins_four checked_all4_0_107_108 (joins_four checked_all4_0_108_112 (joins_four checked_all4_0_112_113 (joins_four checked_all4_0_113_115 (joins_four checked_all4_0_115_120 (joins_four checked_all4_0_120_125 (joins_four checked_all4_0_125_127 (joins_four checked_all4_0_127_129 (joins_four checked_all4_0_129_132 (joins_four checked_all4_0_132_139 (joins_four checked_all4_0_139_147 (joins_four checked_all4_0_147_155 (checked_all4_0_155_160))))))))))))))))))))))))))))))))))))))))))))))))))) p h

theorem full_numeric_four0 (a b c d : VC) (x y z t : Int)
    (A : matrix0 a b=some x) (B : matrix0 b c=some y)
    (C : matrix0 c d=some z) (D : matrix0 d a=some t)
    (R : high0.residue a+high0.residue b+high0.residue c+high0.residue d=0) :
    x+y+z+t≤20000 := by
  apply verified_slices_four matrix0 high0 ?_ all_heavy_slices4_0 a b c d x y z t A B C D R
  intro a b x A H
  exact matrix_heavy_mem _ _ _ _ _ _ _ (pairOK0 a b) A (by omega)

theorem actual_endpoint_four0 (a b c d : VC) (x y z t : Int)
    (A : (b,x)∈(literalRays suppliedTape0 high0.residue).arcs a)
    (B : (c,y)∈(literalRays suppliedTape0 high0.residue).arcs b)
    (C : (d,z)∈(literalRays suppliedTape0 high0.residue).arcs c)
    (D : (a,t)∈(literalRays suppliedTape0 high0.residue).arcs d)
    (R : high0.residue a+high0.residue b+high0.residue c+high0.residue d=0) :
    x+y+z+t≤20000 := by
  have grow (i j : VC) (w : Int) (H : (j,w)∈(literalRays suppliedTape0 high0.residue).arcs i) :
      ∃ W, matrix0 i j=some W ∧ w≤W := by
    obtain ⟨k,K,E⟩ := literalRays_arc _ _ _ _ _ H
    obtain ⟨W,P,Q,_,_⟩ := calibratedWeight _ _ _ _ _ _ _ _ tapeOK0 (pairOK0 i j) K E
    exact ⟨W,P,Q⟩
  obtain ⟨X,PX,LX⟩ := grow a b x A
  obtain ⟨Y,PY,LY⟩ := grow b c y B
  obtain ⟨Z,PZ,LZ⟩ := grow c d z C
  obtain ⟨T,PT,LT⟩ := grow d a t D
  have U := full_numeric_four0 a b c d X Y Z T PX PY PZ PT R
  omega

def suppliedHeavy4_1 : List Hot4Edge :=
  checked4_1_0_1 ++ (checked4_1_1_4 ++ (checked4_1_4_6 ++ (checked4_1_6_7 ++ (checked4_1_7_9 ++ (checked4_1_9_19 ++ (checked4_1_19_22 ++ (checked4_1_22_25 ++ (checked4_1_25_26 ++ (checked4_1_26_27 ++ (checked4_1_27_30 ++ (checked4_1_30_31 ++ (checked4_1_31_32 ++ (checked4_1_32_34 ++ (checked4_1_34_35 ++ (checked4_1_35_36 ++ (checked4_1_36_37 ++ (checked4_1_37_43 ++ (checked4_1_43_44 ++ (checked4_1_44_45 ++ (checked4_1_45_52 ++ (checked4_1_52_57 ++ (checked4_1_57_58 ++ (checked4_1_58_65 ++ (checked4_1_65_68 ++ (checked4_1_68_70 ++ (checked4_1_70_71 ++ (checked4_1_71_72 ++ (checked4_1_72_73 ++ (checked4_1_73_74 ++ (checked4_1_74_77 ++ (checked4_1_77_79 ++ (checked4_1_79_80 ++ (checked4_1_80_85 ++ (checked4_1_85_93 ++ (checked4_1_93_100 ++ (checked4_1_100_105 ++ (checked4_1_105_109 ++ (checked4_1_109_110 ++ (checked4_1_110_111 ++ (checked4_1_111_119 ++ (checked4_1_119_127 ++ (checked4_1_127_136 ++ (checked4_1_136_139 ++ (checked4_1_139_140 ++ (checked4_1_140_142 ++ (checked4_1_142_143 ++ (checked4_1_143_146)))))))))))))))))))))))))))))))))))))))))))))))

theorem exact_heavy_starts4_1 : heavyStarts high1=suppliedHeavy4_1 := by
  decide +kernel

theorem heavy_starts_count4_1 : (heavyStarts high1).length=146 := by
  rw [exact_heavy_starts4_1]
  decide +kernel

theorem all_heavy_slices4_1 (p : Hot4Edge) (h : p∈heavyStarts high1) :
    SliceFour matrix1 high1 p := by
  rw [exact_heavy_starts4_1] at h
  exact (joins_four checked_all4_1_0_1 (joins_four checked_all4_1_1_4 (joins_four checked_all4_1_4_6 (joins_four checked_all4_1_6_7 (joins_four checked_all4_1_7_9 (joins_four checked_all4_1_9_19 (joins_four checked_all4_1_19_22 (joins_four checked_all4_1_22_25 (joins_four checked_all4_1_25_26 (joins_four checked_all4_1_26_27 (joins_four checked_all4_1_27_30 (joins_four checked_all4_1_30_31 (joins_four checked_all4_1_31_32 (joins_four checked_all4_1_32_34 (joins_four checked_all4_1_34_35 (joins_four checked_all4_1_35_36 (joins_four checked_all4_1_36_37 (joins_four checked_all4_1_37_43 (joins_four checked_all4_1_43_44 (joins_four checked_all4_1_44_45 (joins_four checked_all4_1_45_52 (joins_four checked_all4_1_52_57 (joins_four checked_all4_1_57_58 (joins_four checked_all4_1_58_65 (joins_four checked_all4_1_65_68 (joins_four checked_all4_1_68_70 (joins_four checked_all4_1_70_71 (joins_four checked_all4_1_71_72 (joins_four checked_all4_1_72_73 (joins_four checked_all4_1_73_74 (joins_four checked_all4_1_74_77 (joins_four checked_all4_1_77_79 (joins_four checked_all4_1_79_80 (joins_four checked_all4_1_80_85 (joins_four checked_all4_1_85_93 (joins_four checked_all4_1_93_100 (joins_four checked_all4_1_100_105 (joins_four checked_all4_1_105_109 (joins_four checked_all4_1_109_110 (joins_four checked_all4_1_110_111 (joins_four checked_all4_1_111_119 (joins_four checked_all4_1_119_127 (joins_four checked_all4_1_127_136 (joins_four checked_all4_1_136_139 (joins_four checked_all4_1_139_140 (joins_four checked_all4_1_140_142 (joins_four checked_all4_1_142_143 (checked_all4_1_143_146)))))))))))))))))))))))))))))))))))))))))))))))) p h

theorem full_numeric_four1 (a b c d : VC) (x y z t : Int)
    (A : matrix1 a b=some x) (B : matrix1 b c=some y)
    (C : matrix1 c d=some z) (D : matrix1 d a=some t)
    (R : high1.residue a+high1.residue b+high1.residue c+high1.residue d=0) :
    x+y+z+t≤20000 := by
  apply verified_slices_four matrix1 high1 ?_ all_heavy_slices4_1 a b c d x y z t A B C D R
  intro a b x A H
  exact matrix_heavy_mem _ _ _ _ _ _ _ (pairOK1 a b) A (by omega)

theorem actual_endpoint_four1 (a b c d : VC) (x y z t : Int)
    (A : (b,x)∈(literalRays suppliedTape1 high1.residue).arcs a)
    (B : (c,y)∈(literalRays suppliedTape1 high1.residue).arcs b)
    (C : (d,z)∈(literalRays suppliedTape1 high1.residue).arcs c)
    (D : (a,t)∈(literalRays suppliedTape1 high1.residue).arcs d)
    (R : high1.residue a+high1.residue b+high1.residue c+high1.residue d=0) :
    x+y+z+t≤20000 := by
  have grow (i j : VC) (w : Int) (H : (j,w)∈(literalRays suppliedTape1 high1.residue).arcs i) :
      ∃ W, matrix1 i j=some W ∧ w≤W := by
    obtain ⟨k,K,E⟩ := literalRays_arc _ _ _ _ _ H
    obtain ⟨W,P,Q,_,_⟩ := calibratedWeight _ _ _ _ _ _ _ _ tapeOK1 (pairOK1 i j) K E
    exact ⟨W,P,Q⟩
  obtain ⟨X,PX,LX⟩ := grow a b x A
  obtain ⟨Y,PY,LY⟩ := grow b c y B
  obtain ⟨Z,PZ,LZ⟩ := grow c d z C
  obtain ⟨T,PT,LT⟩ := grow d a t D
  have U := full_numeric_four1 a b c d X Y Z T PX PY PZ PT R
  omega

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut log := ""
  for n in [``matrix_heavy_mem,``matrix_reverse0,``matrix_reverse1,``matrix_rowCache0,``matrix_rowCache1,
      ``testedCell_sound,``flat4_edge_sound,``verified_slices_four,
    ``exact_heavy_starts4_0,``heavy_starts_count4_0,``all_heavy_slices4_0,``full_numeric_four0,``actual_endpoint_four0,
    ``exact_heavy_starts4_1,``heavy_starts_count4_1,``all_heavy_slices4_1,``full_numeric_four1,``actual_endpoint_four1] do
    let some t := env.find? n | throwError m!"Missing {n}"
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
    let r ← liftTermElabM do
      withOptions (fun o=>o.setBool `pp.fullNames true) do return toString (← Meta.ppExpr t.type)
    log := log ++ toString n ++ " :
" ++ r ++ "
Axioms: " ++ toString ax ++ "

"
  liftIO <| IO.FS.writeFile "TERMINAL_TYPES_AND_AXIOMS.txt" log
end AK3.SSeven.Curvature
