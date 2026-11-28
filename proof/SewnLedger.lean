import SewnIncidence

namespace AK3.SSeven.FreeCap.SewnCount
open Vertex

noncomputable def V {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) := Nat.card (Quot (endpointGlue h))

noncomputable def E {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) := Nat.card (Orbits (opposite h))

noncomputable def F (ds : List Cell) := Nat.card (Orbits (faceForward ds))

theorem V_orbits {ds : List Cell} {ps : Edges} (h : ReductionCap (tape ds ++ [C]) ps) :
    V h = Nat.card (Orbits (vertexStep h)) :=
  (Nat.card_congr (vertexEquiv h)).symm

theorem E_twice {ds : List Cell} {ps : Edges} (h : ReductionCap (tape ds ++ [C]) ps) :
    2 * E h = Nat.card (Place ds) := by
  have ed : E h = Nat.card (Pos (sign : Place ds → Bool)) :=
    Nat.card_congr (edgeEquiv (opposite h) sign (opposite_twice h) (opposite_sign h))
  have d := Nat.card_congr (edgeSplit (opposite h) sign (opposite_twice h) (opposite_sign h))
  rw [Nat.card_prod] at d
  have b : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [b] at d
  rw [ed,d,Nat.mul_comm]

theorem F_exact (ds : List Cell) : F ds = ds.length+1 := face_count ds

theorem euler_iff_vertex_target {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (n : Nat) :
    V h + F ds = E h + 2 * n ↔
      2 * V h + 2 * (ds.length+1) = Nat.card (Place ds) + 4*n := by
  have eq := E_twice h
  rw [F_exact]
  omega

#print axioms V_orbits
#print axioms E_twice
#print axioms euler_iff_vertex_target
end AK3.SSeven.FreeCap.SewnCount
