import AK3Class31Entry
import Mathlib.GroupTheory.QuotientGroup.Defs
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.Class31Square
open AK3.Class31Entry

theorem q_word : qF = Verify.x * Verify.x * Verify.Y * Verify.X * Verify.y := rfl

def qNormal : Subgroup Verify.F := Subgroup.normalClosure ({qF} : Set Verify.F)
instance : qNormal.Normal := Subgroup.normalClosure_normal
abbrev qQuotient := Verify.F ⧸ qNormal

def piQ : Verify.F →* qQuotient := QuotientGroup.mk' qNormal
def xQ : qQuotient := piQ Verify.x
def yQ : qQuotient := piQ Verify.y

theorem q_square : yQ⁻¹ * xQ * yQ = xQ * xQ := by
  have hq : piQ qF = 1 := (QuotientGroup.eq_one_iff qF).2
    (Subgroup.subset_normalClosure (Set.mem_singleton qF))
  rw [q_word] at hq
  simp only [map_mul, map_inv, Verify.X, Verify.Y] at hq
  change xQ * xQ * yQ⁻¹ * xQ⁻¹ * yQ = 1 at hq
  have he : (xQ*xQ) * (yQ⁻¹*xQ*yQ)⁻¹ = 1 :=
    (by group : (xQ*xQ) * (yQ⁻¹*xQ*yQ)⁻¹ = xQ*xQ*yQ⁻¹*xQ⁻¹*yQ).trans hq
  calc
    yQ⁻¹*xQ*yQ = ((xQ*xQ) * (yQ⁻¹*xQ*yQ)⁻¹) * (yQ⁻¹*xQ*yQ) := by rw [he,one_mul]
    _ = xQ*xQ := by group

/-- A height-one word already in shape `a*y` is conjugate to `y`
once the square rule for its particular translation is known. -/
theorem conjugate_normalized {G : Type*} [Group G] (a y : G)
    (h : y⁻¹*a*y = a*a) : (a*a)*y*(a*a)⁻¹ = a*y := by
  have h₁ : a*y = y*(a*a) := by
    calc
      a*y = y*(y⁻¹*a*y) := by group
      _ = _ := by rw [h]
  have h₂ : a*y*a⁻¹ = y*a := by
    rw [h₁]
    group
  calc
    (a*a)*y*(a*a)⁻¹ = a*(a*y*a⁻¹)*a⁻¹ := by group
    _ = a*y := by rw [h₂]; group

theorem xy_conjugate : (xQ*xQ)*yQ*(xQ*xQ)⁻¹ = xQ*yQ :=
  conjugate_normalized xQ yQ q_square

open Lean in
run_cmd do
  for n in [``q_square, ``conjugate_normalized, ``xy_conjugate] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Class31Square
