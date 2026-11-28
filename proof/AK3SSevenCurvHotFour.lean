import AK3SSevenCurvVectorHeavy

namespace AK3.SSeven.Curvature

structure CutBucket where
  floor : Int
  edges : List (VC×Int)
  locator : Nat

def picked (B : CutBucket) (j : VC) : Option (VC×Int) :=
  let p := (B.locator >>> (8*j.val)) &&& 255
  if p=0 then none else B.edges[p-1]?

theorem picked_mem (B : CutBucket) (j : VC) (w : Int) (H : picked B j=some (j,w)) :
    (j,w)∈B.edges := by
  unfold picked at H
  dsimp only at H
  split at H
  · contradiction
  · exact List.mem_of_getElem? H

def cellCover (B : CutBucket) (j : VC) : Option Int→Bool
  | none => true
  | some w =>
    if B.floor < w then decide (picked B j=some (j,w)) else true

theorem cellCover_sound (B : CutBucket) (j : VC) (w : Int) (m : Option Int)
    (E : m=some w) (h : B.floor < w) (G : cellCover B j m=true) :
    (j,w)∈B.edges := by
  exact picked_mem _ _ _ (by simpa only [E,cellCover,ite_eq_left h,decide_eq_true_eq] using G)

def testedCell (B : CutBucket) (j : VC) (m : Option Int) : Bool :=
  if 6642≤B.floor then true else cellCover B j m

theorem testedCell_sound (B : CutBucket) (j : VC) (w : Int) (m : Option Int)
    (E : m=some w) (h : B.floor < w) (W : w≤6642) (G : testedCell B j m=true) :
    (j,w)∈B.edges := by
  have N : ¬6642≤B.floor := by omega
  exact cellCover_sound B j w m E h (by simpa only [testedCell,ite_eq_right N] using G)

structure SparseFour where
  outgoing : VC→CutBucket
  incoming : VC→Fin 5→CutBucket

def remainderPhase (G : TurnGraph VC) (a b c : VC) : Fin 5 :=
  0-(G.residue a+G.residue b+G.residue c)

def endCheck4 (M : VC→VC→Option Int) (_a c : VC) (x y : Int) (p : VC×Int) : Bool :=
  let T := 20000-2*x-y
  if T < p.2 ∧ p.2≤x then
    match M c p.1 with
    | none => true
    | some z => if T < z ∧ z≤x then decide (x+y+z+p.2≤20000) else true
  else true

def middleCheck4 (K : SparseFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (a b : VC) (x : Int) (q : VC×Int) : Bool :=
  if 20000-3*x < q.2 ∧ q.2≤x then
    let B := K.incoming a (remainderPhase G a b q.1)
    decide (B.floor≤20000-2*x-q.2) && B.edges.all (endCheck4 M a q.1 x q.2)
  else true

def startCheck4 (K : SparseFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (a : VC) (p : VC×Int) : Bool :=
  if 5000 < p.2 then
    let B := K.outgoing p.1
    decide (B.floor≤20000-3*p.2) && B.edges.all (middleCheck4 K G M a p.1 p.2)
  else true

def startRow4 (K : SparseFour) (G : TurnGraph VC) (M : VC→VC→Option Int) (a : VC) : Bool :=
  (G.arcs a).all (startCheck4 K G M a)

def outRowCover4 (K : SparseFour) (M : VC→VC→Option Int) (b : VC) : Bool :=
  (List.finRange 208).all (fun c=>testedCell (K.outgoing b) c (M b c))

def inRowCover4 (K : SparseFour) (G : TurnGraph VC) (M : VC→VC→Option Int) (a : VC) : Bool :=
  (List.finRange 208).all (fun d=>testedCell (K.incoming a (G.residue d)) d (M d a))

theorem matrix_heavy_mem (D : VC→RayTape) (I : VC→VC) (G : TurnGraph VC)
    (M : VC→VC→Option Int) (a b : VC) (w : Int)
    (H : matrixCheck D I G M a b=true) (A : M a b=some w) (W : 3432 < w) :
    (b,w)∈G.arcs a := by
  obtain ⟨J,E⟩ := matrixCheck_sound D I G M a b H
  cases T : tapeScan (D a) (D (I b)) with
  | mk ok r =>
    cases ok <;> cases r <;> simp_all [scanCheck]

/-- Every hot quadruple appears in all three successively checked buckets.
The middle and final lists need not be complete below their certified floors. -/
theorem sparse4_sound (K : SparseFour) (G : TurnGraph VC) (M : VC→VC→Option Int)
    (H : ∀ a b x, M a b=some x → 5000 < x → (b,x)∈G.arcs a)
    (Cout : ∀ b c y, M b c=some y → (K.outgoing b).floor < y → (c,y)∈(K.outgoing b).edges)
    (Cin : ∀ a d t, M d a=some t → (K.incoming a (G.residue d)).floor < t →
      (d,t)∈(K.incoming a (G.residue d)).edges)
    (Check : ∀ a, startRow4 K G M a=true)
    (a b c d : VC) (x y z t : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c d=some z) (D : M d a=some t)
    (R : G.residue a+G.residue b+G.residue c+G.residue d=0)
    (F : HotFour x y z t) : x+y+z+t≤20000 := by
  obtain ⟨hx,hy,hz,ht,hxy,hxz,hxt⟩ := F
  have O := List.all_eq_true.mp (Check a) (b,x) (H a b x A hx)
  simp only [startCheck4,ite_eq_left hx,Bool.and_eq_true,decide_eq_true_eq] at O
  have ylo : (K.outgoing b).floor < y := by omega
  have T := List.all_eq_true.mp O.2 (c,y) (Cout b c y B ylo)
  have con : 20000-3*x < y ∧ y≤x := ⟨by omega,hy⟩
  simp only [middleCheck4,ite_eq_left con,Bool.and_eq_true,decide_eq_true_eq] at T
  have phase : remainderPhase G a b c=G.residue d := by
    exact (eq_sub_of_add_eq ((add_comm (G.residue d) (G.residue a+G.residue b+G.residue c)).trans R)).symm
  rw [phase] at T
  have tlo : (K.incoming a (G.residue d)).floor < t := by omega
  have S := List.all_eq_true.mp T.2 (d,t) (Cin a d t D tlo)
  have tl : 20000-2*x-y < t ∧ t≤x := ⟨by omega,ht⟩
  have zl : 20000-2*x-y < z ∧ z≤x := ⟨by omega,hz⟩
  simpa only [endCheck4,ite_eq_left tl,C,ite_eq_left zl,decide_eq_true_eq] using S

end AK3.SSeven.Curvature
