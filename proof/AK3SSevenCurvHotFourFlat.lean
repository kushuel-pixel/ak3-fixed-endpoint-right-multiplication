import AK3SSevenCurvHotFourSym

namespace AK3.SSeven.Curvature

/-- Incoming buckets use the already calibrated reversed row. They are flat,
not split by phase; the end gate checks phase before using a candidate. -/
structure FlatFour where
  outgoing : VC→CutBucket
  mirrored : VC→CutBucket
  flip : VC→VC

def flatEnd (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (a b c : VC) (x y : Int) (p : VC×Int) : Bool :=
  let d := K.flip p.1
  if G.residue d=remainderPhase G a b c then endCheck4 M a c x y (d,p.2) else true

def flatMiddle (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (a b : VC) (x : Int) (q : VC×Int) : Bool :=
  if 20000-3*x < q.2 ∧ q.2≤x then
    let B := K.mirrored a
    decide (B.floor≤20000-2*x-q.2) && B.edges.all (flatEnd K G M a b q.1 x q.2)
  else true

def flatStart (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (a : VC) (p : VC×Int) : Bool :=
  if 5000 < p.2 then
    let B := K.outgoing p.1
    decide (B.floor≤20000-3*p.2) && B.edges.all (flatMiddle K G M a p.1 p.2)
  else true

def flatStartRow (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int) (a : VC) : Bool :=
  (G.arcs a).all (flatStart K G M a)

def flatCoverOut (K : FlatFour) (M : VC→VC→Option Int) (b : VC) : Bool :=
  (List.finRange 208).all (fun c=>testedCell (K.outgoing b) c (M b c))

def flatCoverIn (K : FlatFour) (M : VC→VC→Option Int) (a : VC) : Bool :=
  (List.finRange 208).all (fun d=>testedCell (K.mirrored a) d (M (K.flip a) d))

theorem flat4_sound (K : FlatFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (I : Function.Involutive K.flip)
    (Rev : ∀ a b, M a b=M (K.flip b) (K.flip a))
    (H : ∀ a b x, M a b=some x → 5000 < x → (b,x)∈G.arcs a)
    (cap : ∀ a b x, M a b=some x → x≤6642)
    (Cout : ∀ b, flatCoverOut K M b=true)
    (Cin : ∀ a, flatCoverIn K M a=true)
    (Check : ∀ a, flatStartRow K G M a=true)
    (a b c d : VC) (x y z t : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c d=some z) (D : M d a=some t)
    (R : G.residue a+G.residue b+G.residue c+G.residue d=0)
    (F : HotFour x y z t) : x+y+z+t≤20000 := by
  obtain ⟨hx,hy,hz,ht,hxy,hxz,hxt⟩ := F
  have O := List.all_eq_true.mp (Check a) (b,x) (H a b x A hx)
  simp only [flatStart,ite_eq_left hx,Bool.and_eq_true,decide_eq_true_eq] at O
  have ylo : (K.outgoing b).floor < y := by omega
  have C0 := testedCell_sound _ c y _ B ylo (cap b c y B)
    (List.all_eq_true.mp (Cout b) _ (List.mem_finRange c))
  have T := List.all_eq_true.mp O.2 (c,y) C0
  have con : 20000-3*x < y ∧ y≤x := ⟨by omega,hy⟩
  simp only [flatMiddle,ite_eq_left con,Bool.and_eq_true,decide_eq_true_eq] at T
  have ph : G.residue d=remainderPhase G a b c := by
    exact eq_sub_of_add_eq ((add_comm (G.residue d) (G.residue a+G.residue b+G.residue c)).trans R)
  have tlo : (K.mirrored a).floor < t := by omega
  have D' := (Rev d a).symm.trans D
  have D0 := testedCell_sound _ (K.flip d) t _ D' tlo (cap d a t D)
    (List.all_eq_true.mp (Cin a) _ (List.mem_finRange (K.flip d)))
  have S := List.all_eq_true.mp T.2 (K.flip d,t) D0
  have tl : 20000-2*x-y < t ∧ t≤x := ⟨by omega,ht⟩
  have zl : 20000-2*x-y < z ∧ z≤x := ⟨by omega,hz⟩
  simpa only [flatEnd,I d,ite_eq_left ph,endCheck4,ite_eq_left tl,C,ite_eq_left zl,decide_eq_true_eq] using S

end AK3.SSeven.Curvature
