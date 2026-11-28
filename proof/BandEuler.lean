import BandComponent

namespace AK3.SSeven.FreeCap.Switch
open Equiv SewnCount
open scoped Classical

def deficit (V E F C : Nat) : Int :=
  2*(C:Int) + E - V - F

/-- On a fixed vertex set, one new band never decreases the Euler
deficit. It adds two only when it joins different face cycles already
inside the same connected component. The component setoid here is an
input; the actual seam schedule must still supply this interface. -/
theorem band_deficit {D : Type} [Finite D] [DecidableEq D]
    (p : Perm D) (S : Setoid D) (a b : D) (ab : a≠b)
    (h : p.SameCycle a b → S.r a b) (V E : Nat) :
    deficit V (E+1) (Nat.card (Orbits (twist p a b))) (Nat.card (joinedComponents S a b)) =
      deficit V E (Nat.card (Orbits p)) (Nat.card (Quotient S)) +
        (if S.r a b ∧ ¬p.SameCycle a b then 2 else 0) := by
  classical
  by_cases face : p.SameCycle a b
  · have ec := component_same S a b (h face)
    have ef := card_split ab face
    rw [ec,ef]
    simp [face,deficit]
    omega
  · have ef := card_merge ab face
    by_cases comp : S.r a b
    · rw [component_same S a b comp]
      simp [comp,face,deficit]
      omega
    · have ec := component_merge S a b comp
      simp [comp,deficit]
      omega

theorem band_preserves_zero_of_same_face {D : Type} [Finite D] [DecidableEq D]
    (p : Perm D) (S : Setoid D) (a b : D) (ab : a≠b)
    (face : p.SameCycle a b) (comp : S.r a b) (V E : Nat)
    (zero : deficit V E (Nat.card (Orbits p)) (Nat.card (Quotient S))=0) :
    deficit V (E+1) (Nat.card (Orbits (twist p a b))) (Nat.card (joinedComponents S a b))=0 := by
  classical
  rw [band_deficit p S a b ab (fun _ => comp),zero]
  simp [face]

#print axioms band_deficit
#print axioms band_preserves_zero_of_same_face
end AK3.SSeven.FreeCap.Switch
