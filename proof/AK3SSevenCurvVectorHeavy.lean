import AK3SSevenCurvVecFour

namespace AK3.SSeven.Curvature

def HotTri (x y z : Int) : Prop :=
  3333<x ∧ y≤x ∧ z≤x ∧ 2*x+y>10000 ∧ 2*x+z>10000

def HotFour (x y z t : Int) : Prop :=
  5000<x ∧ y≤x ∧ z≤x ∧ t≤x ∧ 3*x+y>20000 ∧
    2*x+y+z>20000 ∧ 2*x+y+t>20000

theorem hot_tri_rotation (x y z : Int) (B : 10000<x+y+z) :
    HotTri x y z ∨ HotTri y z x ∨ HotTri z x y := by
  unfold HotTri
  omega

theorem hot_four_rotation (x y z t : Int) (B : 20000<x+y+z+t) :
    HotFour x y z t ∨ HotFour y z t x ∨ HotFour z t x y ∨ HotFour t x y z := by
  unfold HotFour
  omega

/-- Only candidates with a heaviest first edge and both necessary
complement cuts need be audited. Cycles may repeat vertices. -/
theorem hotTri_complete {V : Type} (M : V→V→Option Int) (p : V→Fin 5)
    (H : ∀ a b c x y z, M a b=some x → M b c=some y → M c a=some z →
      p a+p b+p c=0 → HotTri x y z → x+y+z≤10000)
    (a b c : V) (x y z : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c a=some z)
    (R : p a+p b+p c=0) : x+y+z≤10000 := by
  by_contra N
  rcases hot_tri_rotation x y z (by omega) with F|F|F
  · have V1 := H a b c x y z A B C R F
    omega
  · have R1 : p b+p c+p a=0 := by convert R using 1; abel
    have V1 := H b c a y z x B C A R1 F
    omega
  · have R1 : p c+p a+p b=0 := by convert R using 1; abel
    have V1 := H c a b z x y C A B R1 F
    omega

theorem hotFour_complete {V : Type} (M : V→V→Option Int) (p : V→Fin 5)
    (H : ∀ a b c d x y z t, M a b=some x → M b c=some y → M c d=some z → M d a=some t →
      p a+p b+p c+p d=0 → HotFour x y z t → x+y+z+t≤20000)
    (a b c d : V) (x y z t : Int)
    (A : M a b=some x) (B : M b c=some y) (C : M c d=some z) (D : M d a=some t)
    (R : p a+p b+p c+p d=0) : x+y+z+t≤20000 := by
  by_contra N
  rcases hot_four_rotation x y z t (by omega) with F|F|F|F
  · have X := H a b c d x y z t A B C D R F
    omega
  · have R1 : p b+p c+p d+p a=0 := by convert R using 1; abel
    have X := H b c d a y z t x B C D A R1 F
    omega
  · have R1 : p c+p d+p a+p b=0 := by convert R using 1; abel
    have X := H c d a b z t x y C D A B R1 F
    omega
  · have R1 : p d+p a+p b+p c=0 := by convert R using 1; abel
    have X := H d a b c t x y z D A B C R1 F
    omega

end AK3.SSeven.Curvature
