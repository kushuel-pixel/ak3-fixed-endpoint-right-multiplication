import AK3Class31Square
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.Class31Shear
open AK3.Class31Entry AK3.Class31Square

def images (p : ℤ) (i : Fin 2) : Verify.F :=
  if i = 0 then Verify.x * Verify.y^p else Verify.y

def shear (p : ℤ) : Verify.F →* Verify.F := FreeGroup.lift (images p)

theorem shear_x (p : ℤ) : shear p Verify.x = Verify.x * Verify.y^p := by
  change FreeGroup.lift (images p) (FreeGroup.of (0 : Fin 2)) = _
  rw [FreeGroup.lift_apply_of]
  rfl

theorem shear_y (p : ℤ) : shear p Verify.y = Verify.y := by
  change FreeGroup.lift (images p) (FreeGroup.of (1 : Fin 2)) = _
  rw [FreeGroup.lift_apply_of]
  rfl

theorem shear_comp (p r : ℤ) (w : Verify.F) :
    shear p (shear r w) = shear (p+r) w := by
  refine FreeGroup.lift_unique ((shear p).comp (shear r)) ?_
  intro j
  fin_cases j
  · change shear p (shear r Verify.x) = Verify.x * Verify.y^(p+r)
    rw [shear_x, map_mul, shear_x, map_zpow, shear_y, mul_assoc, ← zpow_add]
  · change shear p (shear r Verify.y) = Verify.y
    simp only [shear_y]

theorem shear_zero (w : Verify.F) : shear 0 w = w := by
  symm
  refine FreeGroup.lift_unique (MonoidHom.id Verify.F) ?_
  intro j
  fin_cases j
  · change Verify.x = Verify.x * Verify.y^(0 : ℤ)
    rw [zpow_zero,mul_one]
  · rfl

theorem shear_cancel_left (p : ℤ) (w : Verify.F) :
    shear (-p) (shear p w) = w := by
  rw [shear_comp, neg_add_cancel, shear_zero]

theorem shear_cancel_right (p : ℤ) (w : Verify.F) :
    shear p (shear (-p) w) = w := by
  rw [shear_comp, add_neg_cancel, shear_zero]

def shearEquiv (p : ℤ) : Verify.F ≃* Verify.F where
  toFun := shear p
  invFun := shear (-p)
  left_inv := shear_cancel_left p
  right_inv := shear_cancel_right p
  map_mul' := map_mul (shear p)

def family (p : ℤ) : Verify.F :=
  Verify.x * Verify.y^p * Verify.x * Verify.y⁻¹ * Verify.x⁻¹ * Verify.y

theorem shear_q (p : ℤ) : shear p qF = family p := by
  rw [q_word]
  simp only [family, Verify.X, Verify.Y, map_mul, map_inv, shear_x, shear_y]
  group

theorem f_word : f = Verify.x⁻¹ * Verify.y^(3 : ℕ) * Verify.x * (Verify.y⁻¹)^(4 : ℕ) := rfl

theorem shear_f (p : ℤ) :
    shear p f = Verify.y^(-p) * f * (Verify.y^(-p))⁻¹ := by
  rw [f_word]
  simp only [map_mul,map_inv,map_pow,shear_x,shear_y]
  group

open Lean in
run_cmd do
  for n in [``shearEquiv, ``shear_q, ``shear_f] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Class31Shear
