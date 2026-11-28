import AK3SSevenCurvHotThreeCover

namespace AK3.SSeven.Curvature

theorem local_triangle3 (T : TriBuckets) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (P : phasePointCheck T G=true)
    (cap : ∀ a b w, M a b=some w→w≤6642)
    (a b : VC) (x : Int) (B : CutBucket) (r : Fin 5)
    (E : rem3 G a b=r)
    (H : (T.points r).all (fun c=>testedCell B c (M b c))=true)
    (F : gate3 B (fun c=>M c a) x=true) :
    SliceThree M G (a,b,x) := by
  apply gate3_sound G M B a b x F
  intro c y q p u
  have Q : c∈T.points r := phasePoint_mem T G P c r (q.trans E)
  exact testedCell_sound _ _ _ _ p u (cap b c y p) (List.all_eq_true.mp H c Q)

theorem local_roster_three (T : TriBuckets) (G : TurnGraph VC) (M : VC→VC→Option Int) (I : VC→VC)
    (II : Function.Involutive I)
    (rev : ∀ a b, M a b=M (I b) (I a))
    (phase : ∀ a, G.residue (I a)= -G.residue a)
    (F : ∀ a, firstCheck3 T M I a=true)
    (C : ∀ p∈firstCatalogue3 T, SliceThree M G p)
    (a b c : VC) (x y z : Int)
    (U : M a b=some x) (V : M b c=some y) (W : M c a=some z)
    (R : G.residue a+G.residue b+G.residue c=0) :
    x+y+z≤10000 := by
  apply selected_slices_three M G I II rev phase ?_ a b c x y z U V W R
  intro a b x i u h
  have K := firstCheck_mem3 T M I a b x (F a) i u h
  exact C _ (firstCatalogue_mem3 T a b x K)

end AK3.SSeven.Curvature
