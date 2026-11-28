import SwitchMerge
import Mathlib.SetTheory.Cardinal.NatCard

namespace AK3.SSeven.FreeCap.Switch
open Equiv SewnCount

section
variable {D : Type} [DecidableEq D] (a b : D) (ab : a ≠ b)

def keepOne (x : D) : {d : D // d ≠ b} :=
  if h : x=b then ⟨a,ab⟩ else ⟨x,h⟩

def collapsedPointEquiv : Quot (Collapse a b) ≃ {d : D // d ≠ b} where
  toFun := Quot.lift (keepOne a b ab) (by
    rintro x y ⟨rfl,rfl⟩
    simp [keepOne,ab])
  invFun p := Quot.mk _ p.val
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      by_cases h : x=b
      · subst x
        change Quot.mk (Collapse a b) (keepOne a b ab b).val=Quot.mk _ b
        simp only [keepOne]
        exact Quot.sound ⟨rfl,rfl⟩
      · change Quot.mk (Collapse a b) (keepOne a b ab x).val=Quot.mk _ x
        simp [keepOne,h]
  right_inv := by
    rintro ⟨x,h⟩
    change keepOne a b ab x=_
    simp [keepOne,h]

def dropPointEquiv : D ≃ Option {d : D // d ≠ b} where
  toFun x := if h : x=b then none else some ⟨x,h⟩
  invFun x := (x.map Subtype.val).getD b
  left_inv x := by
    by_cases h : x=b <;> simp [h]
  right_inv x := by
    rcases x with _ | ⟨x,h⟩ <;> simp [*]

end

theorem card_point_collapse {D : Type} [Finite D] {a b : D} (ab : a ≠ b) :
    Nat.card (Quot (Collapse a b)) + 1 = Nat.card D := by
  classical
  rw [Nat.card_congr (collapsedPointEquiv a b ab),
    Nat.card_congr (dropPointEquiv b),Finite.card_option]

/-- Two distinct old cycles are merged by the switch, and the actual orbit
quotient loses exactly one class. -/
theorem card_merge {D : Type} [Finite D] [DecidableEq D] {p : Perm D} {a b : D}
    (ab : a ≠ b) (separate : ¬ p.SameCycle a b) :
    Nat.card (Orbits (twist p a b)) + 1 = Nat.card (Orbits p) := by
  have join := (switch_toggle ab).mpr separate
  rw [Nat.card_congr (mergedEquiv p a b join)]
  apply card_point_collapse
  intro eq
  exact separate (Quotient.exact eq)

/-- Switching within one old cycle adds exactly one new class. -/
theorem card_split {D : Type} [Finite D] [DecidableEq D] {p : Perm D} {a b : D}
    (ab : a ≠ b) (joined : p.SameCycle a b) :
    Nat.card (Orbits (twist p a b)) = Nat.card (Orbits p) + 1 := by
  have sep := split_cycle ab joined
  have e := card_merge (p := twist p a b) ab sep
  rw [twist_twice] at e
  exact e.symm

#print axioms card_merge
#print axioms card_split
end AK3.SSeven.FreeCap.Switch
