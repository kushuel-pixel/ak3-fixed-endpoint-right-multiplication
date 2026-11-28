import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Basic
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.RestartCoset
universe u v
variable {C : Type u} {A : Type v} [AddGroup A]

def liftY (y : Equiv.Perm C) : Equiv.Perm (C × A) where
  toFun := fun s => (y s.1,s.2)
  invFun := fun s => (y.symm s.1,s.2)
  left_inv := by rintro ⟨c,z⟩; exact Prod.ext (y.symm_apply_apply c) rfl
  right_inv := by rintro ⟨c,z⟩; exact Prod.ext (y.apply_symm_apply c) rfl

def liftX (x : Equiv.Perm C) (weight : C → A) : Equiv.Perm (C × A) where
  toFun := fun s => (x s.1,s.2 + weight s.1)
  invFun := fun s => (x.symm s.1,s.2 - weight (x.symm s.1))
  left_inv := by
    rintro ⟨c,z⟩
    change (x.symm (x c),z + weight c - weight (x.symm (x c))) = (c,z)
    simp
  right_inv := by
    rintro ⟨c,z⟩
    change (x (x.symm c),z - weight (x.symm c) + weight (x.symm c)) = (c,z)
    simp

theorem liftX_inverse_apply (x : Equiv.Perm C) (weight : C → A) (c : C) (z : A) :
    (liftX x weight).symm (c,z) = (x.symm c,z - weight (x.symm c)) := rfl

def yThree (y : Equiv.Perm C) : Equiv.Perm C := (y.trans y).trans y
def yFour (y : Equiv.Perm C) : Equiv.Perm C := (yThree y).trans y

/-- Chronological `trans` means apply the left step first. If the base permutations
satisfy y^3 x = x y^4 and the edge contribution is constant on y^3-orbits, so do their lifts. -/
theorem liftRelation (x y : Equiv.Perm C) (weight : C → A)
    (base : ∀ c, x (yThree y c) = yFour y (x c))
    (invariant : ∀ c, weight (yThree y c) = weight c) :
    (yThree (liftY (A := A) y)).trans (liftX x weight) =
      (liftX x weight).trans (yFour (liftY (A := A) y)) := by
  apply Equiv.ext
  rintro ⟨c,z⟩
  exact Prod.ext (base c) (congrArg (fun a => z + a) (invariant c))

open Lean in
run_cmd do
  for n in [``liftX_inverse_apply,``liftRelation] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartCoset
