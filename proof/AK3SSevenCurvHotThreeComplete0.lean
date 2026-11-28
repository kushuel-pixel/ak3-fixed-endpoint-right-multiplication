import AK3SSevenCurvCalAudit
import AK3SSevenHotThreeSlices0R0T24
import AK3SSevenHotThreeSlices0R24T59
import AK3SSevenHotThreeSlices0R59T85
import AK3SSevenHotThreeSlices0R85T115
import AK3SSevenHotThreeSlices0R115T131
import AK3SSevenHotThreeSlices0R131T157
import AK3SSevenHotThreeSlices0R157T176
import AK3SSevenHotThreeSlices0R176T203
import AK3SSevenHotThreeSlices0R203T222
import AK3SSevenHotThreeSlices0R222T246
import AK3SSevenHotThreeSlices0R246T290
import AK3SSevenHotThreeSlices0R290T306
import AK3SSevenHotThreeSlices0R306T341
import AK3SSevenHotThreeSlices0R341T371
import AK3SSevenHotThreeSlices0R371T398
import AK3SSevenHotThreeSlices0R398T408
import AK3SSevenHotThreeSlices0R408T432
import AK3SSevenHotThreeSlices0R432T457
import AK3SSevenHotThreeSlices0R457T489
import AK3SSevenHotThreeSlices0R489T512
import AK3SSevenHotThreeSlices0R512T556
import AK3SSevenHotThreeSlices0R556T566
import AK3SSevenHotThreeRoster0R0T8
import AK3SSevenHotThreeRoster0R8T20
import AK3SSevenHotThreeRoster0R20T32
import AK3SSevenHotThreeRoster0R32T44
import AK3SSevenHotThreeRoster0R44T56
import AK3SSevenHotThreeRoster0R56T68
import AK3SSevenHotThreeRoster0R68T80
import AK3SSevenHotThreeRoster0R80T92
import AK3SSevenHotThreeRoster0R92T104
import AK3SSevenHotThreeRoster0R104T116
import AK3SSevenHotThreeRoster0R116T128
import AK3SSevenHotThreeRoster0R128T140
import AK3SSevenHotThreeRoster0R140T152
import AK3SSevenHotThreeRoster0R152T164
import AK3SSevenHotThreeRoster0R164T176
import AK3SSevenHotThreeRoster0R176T188
import AK3SSevenHotThreeRoster0R188T192
import AK3SSevenHotThreeRoster0R192T200
import AK3SSevenHotThreeRoster0R200T208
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

def suppliedStarts3_0 : List Hot3Edge := checked3_0_0_24 ++ (checked3_0_24_59 ++ (checked3_0_59_85 ++ (checked3_0_85_115 ++ (checked3_0_115_131 ++ (checked3_0_131_157 ++ (checked3_0_157_176 ++ (checked3_0_176_203 ++ (checked3_0_203_222 ++ (checked3_0_222_246 ++ (checked3_0_246_290 ++ (checked3_0_290_306 ++ (checked3_0_306_341 ++ (checked3_0_341_371 ++ (checked3_0_371_398 ++ (checked3_0_398_408 ++ (checked3_0_408_432 ++ (checked3_0_432_457 ++ (checked3_0_457_489 ++ (checked3_0_489_512 ++ (checked3_0_512_556 ++ (checked3_0_556_566)))))))))))))))))))))

theorem exact_starts3_0 : firstCatalogue3 firstOnly0=suppliedStarts3_0 := by
  decide +kernel

theorem exact_starts3_count_0 : (firstCatalogue3 firstOnly0).length=566 := by
  rw [exact_starts3_0]
  decide +kernel

theorem all_selected_slices3_0 (p : Hot3Edge) (h : p∈firstCatalogue3 firstOnly0) :
    SliceThree matrix0 high0 p := by
  rw [exact_starts3_0] at h
  exact (joinThree checked_all3_0_0_24 (joinThree checked_all3_0_24_59 (joinThree checked_all3_0_59_85 (joinThree checked_all3_0_85_115 (joinThree checked_all3_0_115_131 (joinThree checked_all3_0_131_157 (joinThree checked_all3_0_157_176 (joinThree checked_all3_0_176_203 (joinThree checked_all3_0_203_222 (joinThree checked_all3_0_222_246 (joinThree checked_all3_0_246_290 (joinThree checked_all3_0_290_306 (joinThree checked_all3_0_306_341 (joinThree checked_all3_0_341_371 (joinThree checked_all3_0_371_398 (joinThree checked_all3_0_398_408 (joinThree checked_all3_0_408_432 (joinThree checked_all3_0_432_457 (joinThree checked_all3_0_457_489 (joinThree checked_all3_0_489_512 (joinThree checked_all3_0_512_556 (checked_all3_0_556_566)))))))))))))))))))))) p h

private theorem exactFirstTiles3_0 :
    List.finRange 208=((tile 208 0 8 (by decide)) ++ ((tile 208 8 12 (by decide)) ++ ((tile 208 20 12 (by decide)) ++ ((tile 208 32 12 (by decide)) ++ ((tile 208 44 12 (by decide)) ++ ((tile 208 56 12 (by decide)) ++ ((tile 208 68 12 (by decide)) ++ ((tile 208 80 12 (by decide)) ++ ((tile 208 92 12 (by decide)) ++ ((tile 208 104 12 (by decide)) ++ ((tile 208 116 12 (by decide)) ++ ((tile 208 128 12 (by decide)) ++ ((tile 208 140 12 (by decide)) ++ ((tile 208 152 12 (by decide)) ++ ((tile 208 164 12 (by decide)) ++ ((tile 208 176 12 (by decide)) ++ ((tile 208 188 4 (by decide)) ++ ((tile 208 192 8 (by decide)) ++ ((tile 208 200 8 (by decide))))))))))))))))))))) := by decide +kernel

theorem first_no_omissions3_0 (a b : VC) (x : Int) (I : a.val≤(flipIndex0 b).val)
    (A : matrix0 a b=some x) (W : 3333<x) :
    (b,x)∈(firstOnly0.first a).edges := by
  have K := List.mem_finRange a
  rw [exactFirstTiles3_0] at K
  exact (joinFirst roster_0_0_8 (joinFirst roster_0_8_20 (joinFirst roster_0_20_32 (joinFirst roster_0_32_44 (joinFirst roster_0_44_56 (joinFirst roster_0_56_68 (joinFirst roster_0_68_80 (joinFirst roster_0_80_92 (joinFirst roster_0_92_104 (joinFirst roster_0_104_116 (joinFirst roster_0_116_128 (joinFirst roster_0_128_140 (joinFirst roster_0_140_152 (joinFirst roster_0_152_164 (joinFirst roster_0_164_176 (joinFirst roster_0_176_188 (joinFirst roster_0_188_192 (joinFirst roster_0_192_200 (roster_0_200_208))))))))))))))))))) a b x K I A W

theorem full_numeric_three0 (a b c : VC) (x y z : Int)
    (A : matrix0 a b=some x) (B : matrix0 b c=some y) (C : matrix0 c a=some z)
    (R : high0.residue a+high0.residue b+high0.residue c=0) : x+y+z≤10000 := by
  apply selected_slices_three matrix0 high0 flipIndex0 flip_invol0 matrix_reverse0
    phase_flip0 ?_ a b c x y z A B C R
  intro a b x J H W
  exact all_selected_slices3_0 _ (firstCatalogue_mem3 firstOnly0 a b x (first_no_omissions3_0 a b x J H W))

theorem actual_endpoint_three0 (a b c : VC) (x y z : Int)
    (A : (b,x)∈(literalRays suppliedTape0 high0.residue).arcs a)
    (B : (c,y)∈(literalRays suppliedTape0 high0.residue).arcs b)
    (C : (a,z)∈(literalRays suppliedTape0 high0.residue).arcs c)
    (R : high0.residue a+high0.residue b+high0.residue c=0) : x+y+z≤10000 := by
  have grow (i j : VC) (w : Int) (H : (j,w)∈(literalRays suppliedTape0 high0.residue).arcs i) :
      ∃ W, matrix0 i j=some W ∧ w≤W := by
    obtain ⟨k,K,E⟩ := literalRays_arc _ _ _ _ _ H
    obtain ⟨W,P,Q,_,_⟩ := calibratedWeight _ _ _ _ _ _ _ _ tapeOK0 (pairOK0 i j) K E
    exact ⟨W,P,Q⟩
  obtain ⟨X,PX,LX⟩ := grow a b x A
  obtain ⟨Y,PY,LY⟩ := grow b c y B
  obtain ⟨Z,PZ,LZ⟩ := grow c a z C
  have U := full_numeric_three0 a b c X Y Z PX PY PZ R
  omega

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut log := ""
  for n in [``gate3_sound,``selected_slices_three,``lane14_index,``scanFirst14_mem,``pairBase_le,``suffixRoster_mem,``phasePoint_mem,``local_triangle3,``phase_flip0,``firstPhaseOK0,``exact_starts3_0,``exact_starts3_count_0,``all_selected_slices3_0,``first_no_omissions3_0,``full_numeric_three0,``actual_endpoint_three0] do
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
