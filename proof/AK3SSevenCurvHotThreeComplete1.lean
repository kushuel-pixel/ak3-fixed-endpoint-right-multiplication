import AK3SSevenCurvCalAudit
import AK3SSevenHotThreeSlices1R0T20
import AK3SSevenHotThreeSlices1R20T48
import AK3SSevenHotThreeSlices1R48T89
import AK3SSevenHotThreeSlices1R89T110
import AK3SSevenHotThreeSlices1R110T134
import AK3SSevenHotThreeSlices1R134T171
import AK3SSevenHotThreeSlices1R171T206
import AK3SSevenHotThreeSlices1R206T214
import AK3SSevenHotThreeSlices1R214T245
import AK3SSevenHotThreeSlices1R245T271
import AK3SSevenHotThreeSlices1R271T290
import AK3SSevenHotThreeSlices1R290T314
import AK3SSevenHotThreeSlices1R314T351
import AK3SSevenHotThreeSlices1R351T363
import AK3SSevenHotThreeSlices1R363T374
import AK3SSevenHotThreeSlices1R374T389
import AK3SSevenHotThreeSlices1R389T419
import AK3SSevenHotThreeSlices1R419T429
import AK3SSevenHotThreeSlices1R429T448
import AK3SSevenHotThreeSlices1R448T453
import AK3SSevenHotThreeSlices1R453T465
import AK3SSevenHotThreeSlices1R465T477
import AK3SSevenHotThreeSlices1R477T495
import AK3SSevenHotThreeSlices1R495T514
import AK3SSevenHotThreeSlices1R514T540
import AK3SSevenHotThreeSlices1R540T584
import AK3SSevenHotThreeSlices1R584T608
import AK3SSevenHotThreeSlices1R608T617
import AK3SSevenHotThreeSlices1R617T619
import AK3SSevenHotThreeRoster1R0T12
import AK3SSevenHotThreeRoster1R12T24
import AK3SSevenHotThreeRoster1R24T36
import AK3SSevenHotThreeRoster1R36T48
import AK3SSevenHotThreeRoster1R48T60
import AK3SSevenHotThreeRoster1R60T72
import AK3SSevenHotThreeRoster1R72T84
import AK3SSevenHotThreeRoster1R84T96
import AK3SSevenHotThreeRoster1R96T108
import AK3SSevenHotThreeRoster1R108T120
import AK3SSevenHotThreeRoster1R120T132
import AK3SSevenHotThreeRoster1R132T144
import AK3SSevenHotThreeRoster1R144T156
import AK3SSevenHotThreeRoster1R156T168
import AK3SSevenHotThreeRoster1R168T180
import AK3SSevenHotThreeRoster1R180T192
import AK3SSevenHotThreeRoster1R192T204
import AK3SSevenHotThreeRoster1R204T208
namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false

private theorem joinThree {M : VC→VC→Option Int} {G : TurnGraph VC}
    {A B : List Hot3Edge} (H₁ : ∀ p∈A, SliceThree M G p) (H₂ : ∀ p∈B, SliceThree M G p) :
    ∀ p∈A++B, SliceThree M G p := by
  intro p h
  rcases List.mem_append.mp h with A|B
  · exact H₁ p A
  · exact H₂ p B

private abbrev GoodFirst (T : TriBuckets) (M : VC→VC→Option Int) (I : VC→VC) (l : List VC) : Prop :=
  ∀ a b x, a∈l → a.val≤(I b).val → M a b=some x → 3333<x → (b,x)∈(T.first a).edges

private theorem joinFirst {T : TriBuckets} {M : VC→VC→Option Int} {I : VC→VC} {L R : List VC}
    (A : GoodFirst T M I L) (B : GoodFirst T M I R) : GoodFirst T M I (L++R) := by
  intro a b x H I Hx W
  rcases List.mem_append.mp H with E|E
  · exact A a b x E I Hx W
  · exact B a b x E I Hx W

def suppliedStarts3_1 : List Hot3Edge := checked3_1_0_20 ++ (checked3_1_20_48 ++ (checked3_1_48_89 ++ (checked3_1_89_110 ++ (checked3_1_110_134 ++ (checked3_1_134_171 ++ (checked3_1_171_206 ++ (checked3_1_206_214 ++ (checked3_1_214_245 ++ (checked3_1_245_271 ++ (checked3_1_271_290 ++ (checked3_1_290_314 ++ (checked3_1_314_351 ++ (checked3_1_351_363 ++ (checked3_1_363_374 ++ (checked3_1_374_389 ++ (checked3_1_389_419 ++ (checked3_1_419_429 ++ (checked3_1_429_448 ++ (checked3_1_448_453 ++ (checked3_1_453_465 ++ (checked3_1_465_477 ++ (checked3_1_477_495 ++ (checked3_1_495_514 ++ (checked3_1_514_540 ++ (checked3_1_540_584 ++ (checked3_1_584_608 ++ (checked3_1_608_617 ++ (checked3_1_617_619))))))))))))))))))))))))))))

theorem exact_starts3_1 : firstCatalogue3 firstOnly1=suppliedStarts3_1 := by
  decide +kernel

theorem exact_starts3_count_1 : (firstCatalogue3 firstOnly1).length=619 := by
  rw [exact_starts3_1]
  decide +kernel

theorem all_selected_slices3_1 (p : Hot3Edge) (h : p∈firstCatalogue3 firstOnly1) :
    SliceThree matrix1 high1 p := by
  rw [exact_starts3_1] at h
  exact (joinThree checked_all3_1_0_20 (joinThree checked_all3_1_20_48 (joinThree checked_all3_1_48_89 (joinThree checked_all3_1_89_110 (joinThree checked_all3_1_110_134 (joinThree checked_all3_1_134_171 (joinThree checked_all3_1_171_206 (joinThree checked_all3_1_206_214 (joinThree checked_all3_1_214_245 (joinThree checked_all3_1_245_271 (joinThree checked_all3_1_271_290 (joinThree checked_all3_1_290_314 (joinThree checked_all3_1_314_351 (joinThree checked_all3_1_351_363 (joinThree checked_all3_1_363_374 (joinThree checked_all3_1_374_389 (joinThree checked_all3_1_389_419 (joinThree checked_all3_1_419_429 (joinThree checked_all3_1_429_448 (joinThree checked_all3_1_448_453 (joinThree checked_all3_1_453_465 (joinThree checked_all3_1_465_477 (joinThree checked_all3_1_477_495 (joinThree checked_all3_1_495_514 (joinThree checked_all3_1_514_540 (joinThree checked_all3_1_540_584 (joinThree checked_all3_1_584_608 (joinThree checked_all3_1_608_617 (checked_all3_1_617_619))))))))))))))))))))))))))))) p h

private theorem exactFirstTiles3_1 :
    List.finRange 208=((tile 208 0 12 (by decide)) ++ ((tile 208 12 12 (by decide)) ++ ((tile 208 24 12 (by decide)) ++ ((tile 208 36 12 (by decide)) ++ ((tile 208 48 12 (by decide)) ++ ((tile 208 60 12 (by decide)) ++ ((tile 208 72 12 (by decide)) ++ ((tile 208 84 12 (by decide)) ++ ((tile 208 96 12 (by decide)) ++ ((tile 208 108 12 (by decide)) ++ ((tile 208 120 12 (by decide)) ++ ((tile 208 132 12 (by decide)) ++ ((tile 208 144 12 (by decide)) ++ ((tile 208 156 12 (by decide)) ++ ((tile 208 168 12 (by decide)) ++ ((tile 208 180 12 (by decide)) ++ ((tile 208 192 12 (by decide)) ++ ((tile 208 204 4 (by decide)))))))))))))))))))) := by decide +kernel

theorem first_no_omissions3_1 (a b : VC) (x : Int) (I : a.val≤(flipIndex1 b).val)
    (A : matrix1 a b=some x) (W : 3333<x) :
    (b,x)∈(firstOnly1.first a).edges := by
  have K := List.mem_finRange a
  rw [exactFirstTiles3_1] at K
  exact (joinFirst roster_1_0_12 (joinFirst roster_1_12_24 (joinFirst roster_1_24_36 (joinFirst roster_1_36_48 (joinFirst roster_1_48_60 (joinFirst roster_1_60_72 (joinFirst roster_1_72_84 (joinFirst roster_1_84_96 (joinFirst roster_1_96_108 (joinFirst roster_1_108_120 (joinFirst roster_1_120_132 (joinFirst roster_1_132_144 (joinFirst roster_1_144_156 (joinFirst roster_1_156_168 (joinFirst roster_1_168_180 (joinFirst roster_1_180_192 (joinFirst roster_1_192_204 (roster_1_204_208)))))))))))))))))) a b x K I A W

theorem full_numeric_three1 (a b c : VC) (x y z : Int)
    (A : matrix1 a b=some x) (B : matrix1 b c=some y) (C : matrix1 c a=some z)
    (R : high1.residue a+high1.residue b+high1.residue c=0) : x+y+z≤10000 := by
  apply selected_slices_three matrix1 high1 flipIndex1 flip_invol1 matrix_reverse1
    phase_flip1 ?_ a b c x y z A B C R
  intro a b x J H W
  exact all_selected_slices3_1 _ (firstCatalogue_mem3 firstOnly1 a b x (first_no_omissions3_1 a b x J H W))

theorem actual_endpoint_three1 (a b c : VC) (x y z : Int)
    (A : (b,x)∈(literalRays suppliedTape1 high1.residue).arcs a)
    (B : (c,y)∈(literalRays suppliedTape1 high1.residue).arcs b)
    (C : (a,z)∈(literalRays suppliedTape1 high1.residue).arcs c)
    (R : high1.residue a+high1.residue b+high1.residue c=0) : x+y+z≤10000 := by
  have grow (i j : VC) (w : Int) (H : (j,w)∈(literalRays suppliedTape1 high1.residue).arcs i) :
      ∃ W, matrix1 i j=some W ∧ w≤W := by
    obtain ⟨k,K,E⟩ := literalRays_arc _ _ _ _ _ H
    obtain ⟨W,P,Q,_,_⟩ := calibratedWeight _ _ _ _ _ _ _ _ tapeOK1 (pairOK1 i j) K E
    exact ⟨W,P,Q⟩
  obtain ⟨X,PX,LX⟩ := grow a b x A
  obtain ⟨Y,PY,LY⟩ := grow b c y B
  obtain ⟨Z,PZ,LZ⟩ := grow c a z C
  have U := full_numeric_three1 a b c X Y Z PX PY PZ R
  omega

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut log := ""
  for n in [``gate3_sound,``selected_slices_three,``lane14_index,``scanFirst14_mem,``pairBase_le,``suffixRoster_mem,``phasePoint_mem,``local_triangle3,``phase_flip1,``firstPhaseOK1,``exact_starts3_1,``exact_starts3_count_1,``all_selected_slices3_1,``first_no_omissions3_1,``full_numeric_three1,``actual_endpoint_three1] do
    let some t := env.find? n | throwError m!"Missing {n}"
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axiom in {n}"
    let r ← liftTermElabM do
      withOptions (fun o=>o.setBool `pp.fullNames true) do return toString (← Meta.ppExpr t.type)
    log := log ++ toString n ++ " :
" ++ r ++ "
Axioms: " ++ toString ax ++ "

"
  liftIO <| IO.FS.writeFile "TERMINAL_TYPES_AND_AXIOMS.txt" log

end AK3.SSeven.Curvature
