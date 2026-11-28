import AK3SSevenCurvHotFourEdge

namespace AK3.SSeven.Curvature

abbrev Hot4Edge := VC×VC×Int

def SliceFour (M : VC→VC→Option Int) (G : TurnGraph VC) (p : Hot4Edge) : Prop :=
  ∀ (c d : VC) (y z t : Int), M p.2.1 c=some y → M c d=some z → M d p.1=some t →
    G.residue p.1+G.residue p.2.1+G.residue c+G.residue d=0 →
    HotFour p.2.2 y z t → p.2.2+y+z+t≤20000

def heavyStarts (G : TurnGraph VC) : List Hot4Edge :=
  (List.finRange 208).flatMap (fun a => (G.arcs a).filterMap (fun (b,w) =>
    if 5000<w then some (a,b,w) else none))

theorem heavyStarts_mem (G : TurnGraph VC) (a b : VC) (x : Int)
    (H : (b,x)∈G.arcs a) (W : 5000<x) : (a,b,x)∈heavyStarts G := by
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_finRange a,List.mem_filterMap.mpr ⟨(b,x),H,?_⟩⟩
  simp [W]

theorem verified_slices_four (M : VC→VC→Option Int) (G : TurnGraph VC)
    (H : ∀ a b x, M a b=some x → 5000 < x → (b,x)∈G.arcs a)
    (K : ∀ p∈heavyStarts G, SliceFour M G p)
    (a b c d : VC) (x y z t : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c d=some z) (D : M d a=some t)
    (R : G.residue a+G.residue b+G.residue c+G.residue d=0) :
    x+y+z+t≤20000 := by
  apply hotFour_complete M G.residue ?_ a b c d x y z t A B C D R
  intro a b c d x y z t A B C D R Ht
  exact K (a,b,x) (heavyStarts_mem G a b x (H a b x A Ht.1) Ht.1) c d y z t B C D R Ht

theorem exact_matrix_cap0 (a b : VC) (w : Int) (H : matrix0 a b=some w) : w≤6642 :=
  matrixBound _ _ _ _ _ _ _ (pairOK0 a b) H

theorem exact_matrix_cap1 (a b : VC) (w : Int) (H : matrix1 a b=some w) : w≤6642 :=
  matrixBound _ _ _ _ _ _ _ (pairOK1 a b) H

end AK3.SSeven.Curvature
