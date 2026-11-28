import AK3SSevenCurvHotFourCases
import AK3SSevenCurvShort

namespace AK3.SSeven.Curvature

def sortedMiddle (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (a b : VC) (x : Int) (q : VC×Int) : Bool :=
  if 20000-3*x < q.2 ∧ q.2≤x then
    let B := K.mirrored a
    let need := 20000-2*x-q.2
    decide (B.floor≤need) && aboveAll need (flatEnd K G M a b q.1 x q.2) B.edges
  else true

def sortedStart (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (a : VC) (p : VC×Int) : Bool :=
  if 5000 < p.2 then
    let B := K.outgoing p.1
    inOrder (K.mirrored a).edges &&
      decide (B.floor≤20000-3*p.2) && B.edges.all (sortedMiddle K G M a p.1 p.2)
  else true

theorem sorted4_edge_sound (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (I : Function.Involutive K.flip)
    (Rev : ∀ a b, M a b=M (K.flip b) (K.flip a))
    (cap : ∀ a b x, M a b=some x → x≤6642)
    (a b c d : VC) (x y z t : Int)
    (Cout : flatCoverOut K M b=true)
    (Cin : flatCoverIn K M a=true)
    (Check : sortedStart K G M a (b,x)=true)
    (B : M b c=some y) (C : M c d=some z) (D : M d a=some t)
    (R : G.residue a+G.residue b+G.residue c+G.residue d=0)
    (F : HotFour x y z t) : x+y+z+t≤20000 := by
  obtain ⟨hx,hy,hz,ht,hxy,hxz,hxt⟩ := F
  have O := Check
  simp only [sortedStart,ite_eq_left hx,Bool.and_eq_true,decide_eq_true_eq] at O
  have A := O.1.2
  have ylo : (K.outgoing b).floor < y := by omega
  have C0 := testedCell_sound _ c y _ B ylo (cap b c y B)
    (List.all_eq_true.mp Cout _ (List.mem_finRange c))
  have T := List.all_eq_true.mp O.2 (c,y) C0
  have con : 20000-3*x < y ∧ y≤x := ⟨by omega,hy⟩
  simp only [sortedMiddle,ite_eq_left con,Bool.and_eq_true,decide_eq_true_eq] at T
  have ph : G.residue d=remainderPhase G a b c := by
    exact eq_sub_of_add_eq ((add_comm (G.residue d) (G.residue a+G.residue b+G.residue c)).trans R)
  have tlo : (K.mirrored a).floor < t := by omega
  have D' := (Rev d a).symm.trans D
  have D0 := testedCell_sound _ (K.flip d) t _ D' tlo (cap d a t D)
    (List.all_eq_true.mp Cin _ (List.mem_finRange (K.flip d)))
  have S := aboveAll_sound _ _ _ (K.flip d,t) O.1.1 T.2 D0 (by change 20000-2*x-y<t; omega)
  have tl : 20000-2*x-y < t ∧ t≤x := ⟨by omega,ht⟩
  have zl : 20000-2*x-y < z ∧ z≤x := ⟨by omega,hz⟩
  simpa only [flatEnd,I d,ite_eq_left ph,endCheck4,ite_eq_left tl,C,ite_eq_left zl,decide_eq_true_eq] using S

end AK3.SSeven.Curvature
