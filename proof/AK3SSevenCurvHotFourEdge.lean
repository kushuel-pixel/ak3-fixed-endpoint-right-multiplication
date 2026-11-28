import AK3SSevenCurvHotFourFlat

namespace AK3.SSeven.Curvature

theorem flat4_edge_sound (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (I : Function.Involutive K.flip)
    (Rev : ∀ a b, M a b=M (K.flip b) (K.flip a))
    (cap : ∀ a b x, M a b=some x → x≤6642)
    (a b c d : VC) (x y z t : Int)
    (Cout : flatCoverOut K M b=true)
    (Cin : flatCoverIn K M a=true)
    (Check : flatStart K G M a (b,x)=true)
    (B : M b c=some y) (C : M c d=some z) (D : M d a=some t)
    (R : G.residue a+G.residue b+G.residue c+G.residue d=0)
    (F : HotFour x y z t) : x+y+z+t≤20000 := by
  obtain ⟨hx,hy,hz,ht,hxy,hxz,hxt⟩ := F
  have O := Check
  simp only [flatStart,ite_eq_left hx,Bool.and_eq_true,decide_eq_true_eq] at O
  have ylo : (K.outgoing b).floor < y := by omega
  have C0 := testedCell_sound _ c y _ B ylo (cap b c y B)
    (List.all_eq_true.mp Cout _ (List.mem_finRange c))
  have T := List.all_eq_true.mp O.2 (c,y) C0
  have con : 20000-3*x < y ∧ y≤x := ⟨by omega,hy⟩
  simp only [flatMiddle,ite_eq_left con,Bool.and_eq_true,decide_eq_true_eq] at T
  have ph : G.residue d=remainderPhase G a b c := by
    exact eq_sub_of_add_eq ((add_comm (G.residue d) (G.residue a+G.residue b+G.residue c)).trans R)
  have tlo : (K.mirrored a).floor < t := by omega
  have D' := (Rev d a).symm.trans D
  have D0 := testedCell_sound _ (K.flip d) t _ D' tlo (cap d a t D)
    (List.all_eq_true.mp Cin _ (List.mem_finRange (K.flip d)))
  have S := List.all_eq_true.mp T.2 (K.flip d,t) D0
  have tl : 20000-2*x-y < t ∧ t≤x := ⟨by omega,ht⟩
  have zl : 20000-2*x-y < z ∧ z≤x := ⟨by omega,hz⟩
  simpa only [flatEnd,I d,ite_eq_left ph,endCheck4,ite_eq_left tl,C,ite_eq_left zl,decide_eq_true_eq] using S

end AK3.SSeven.Curvature
