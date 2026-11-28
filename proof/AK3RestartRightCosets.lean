import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Logic.Equiv.Basic
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.RestartCoset

universe u
variable {G : Type u} [Group G]

/-- Right cosets Jg, using the actual subgroup right-coset setoid. -/
abbrev RightCosets (J : Subgroup G) := Quotient (QuotientGroup.rightRel J)

def coset (J : Subgroup G) (g : G) : RightCosets J := Quotient.mk _ g

def rightMove (J : Subgroup G) (g : G) : RightCosets J → RightCosets J :=
  Quotient.map' (fun a => a*g) (by
    intro a b hab
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    simpa [mul_assoc] using hab)

theorem rightMove_mk (J : Subgroup G) (g a : G) :
    rightMove J g (coset J a) = coset J (a*g) := rfl

theorem rightMove_mul (J : Subgroup G) (a b : G) (c : RightCosets J) :
    rightMove J (a*b) c = rightMove J b (rightMove J a c) := by
  induction c using Quotient.ind with
  | _ d =>
    change coset J (d*(a*b)) = coset J ((d*a)*b)
    rw [mul_assoc]

theorem rightMove_one (J : Subgroup G) (c : RightCosets J) :
    rightMove J 1 c = c := by
  induction c using Quotient.ind with
  | _ a =>
    change coset J (a*1) = coset J a
    rw [mul_one]

def rightPerm (J : Subgroup G) (g : G) : Equiv.Perm (RightCosets J) where
  toFun := rightMove J g
  invFun := rightMove J g⁻¹
  left_inv c := by
    rw [← rightMove_mul,mul_inv_cancel,rightMove_one]
  right_inv c := by
    rw [← rightMove_mul,inv_mul_cancel,rightMove_one]

theorem rightPerm_mul (J : Subgroup G) (g h : G) :
    rightPerm J (g*h) = (rightPerm J g).trans (rightPerm J h) := by
  apply Equiv.ext
  exact rightMove_mul J g h

theorem rightPerm_base_iff (J : Subgroup G) (g : G) :
    rightPerm J g (coset J 1) = coset J 1 ↔ g ∈ J := by
  change Quotient.mk (QuotientGroup.rightRel J) (1*g) = Quotient.mk _ 1 ↔ g ∈ J
  rw [one_mul,Quotient.eq,QuotientGroup.rightRel_apply]
  simp

open Lean in
run_cmd do
  for n in [``rightPerm_mul,``rightPerm_base_iff] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartCoset
