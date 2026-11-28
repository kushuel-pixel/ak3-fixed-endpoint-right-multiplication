import AK3RestartPZeroBinding

namespace AK3.RestartScalarControls
open AK3.RestartP0 AK3.RestartHistory
open Verify.AtomicSemantics Verify.ReducedWords
noncomputable section

def firstWord : Word := [xLetter,xLetter,YLetter,XLetter,yLetter,yLetter]
def secondWord : Word := [xLetter,xLetter,yLetter,yLetter,yLetter,XLetter,YLetter]
def mixedReduced : Word := [yLetter,yLetter,xLetter,xLetter,yLetter,yLetter,yLetter,
  XLetter,YLetter,YLetter,YLetter]

private theorem p_eq : P0 = FreeGroup.mk pReduced := by
  have e : FreeGroup.toWord P0 = pReduced := congrArg Prod.fst reduced_pair
  exact FreeGroup.mk_toWord.symm.trans (congrArg FreeGroup.mk e)
private theorem q_eq : Q0 = FreeGroup.mk qReduced := by
  have e : FreeGroup.toWord Q0 = qReduced := congrArg Prod.snd reduced_pair
  exact FreeGroup.mk_toWord.symm.trans (congrArg FreeGroup.mk e)

theorem mixed_reduced : FreeGroup.toWord (Q0*P0⁻¹) = mixedReduced := by
  rw [q_eq,p_eq,FreeGroup.inv_mk,FreeGroup.mul_mk,FreeGroup.toWord_mk]
  decide +kernel

theorem literal_controls :
    FreeGroup.IsReduced firstWord ∧ FreeGroup.IsReduced secondWord := by
  unfold firstWord secondWord FreeGroup.IsReduced
  decide +kernel

theorem first_conjugate :
    Verify.y^(2:ℕ) * FreeGroup.mk firstWord * (Verify.y^(2:ℕ))⁻¹ = Q0 := by
  rw [q_eq]
  change Verify.y^(2:ℕ) * (Verify.x^(2:ℕ)*Verify.y⁻¹*Verify.x⁻¹*Verify.y^(2:ℕ)) *
      (Verify.y^(2:ℕ))⁻¹ =
    Verify.y^(2:ℕ)*Verify.x^(2:ℕ)*Verify.y⁻¹*Verify.x⁻¹
  group

theorem second_conjugate :
    Verify.y^(2:ℕ) * FreeGroup.mk secondWord * (Verify.y^(2:ℕ))⁻¹ = Q0*P0⁻¹ := by
  have er : Q0*P0⁻¹ = FreeGroup.mk mixedReduced :=
    FreeGroup.mk_toWord.symm.trans (congrArg FreeGroup.mk mixed_reduced)
  rw [er]
  change Verify.y^(2:ℕ) * (Verify.x^(2:ℕ)*Verify.y^(3:ℕ)*Verify.x⁻¹*Verify.y⁻¹) *
      (Verify.y^(2:ℕ))⁻¹ =
      Verify.y^(2:ℕ)*Verify.x^(2:ℕ)*Verify.y^(3:ℕ)*Verify.x⁻¹*(Verify.y⁻¹)^(3:ℕ)
  group

theorem zero_history_positive :
    (∃ g : Verify.F, g * FreeGroup.mk firstWord * g⁻¹ ∈
      Subgroup.closure {(actual initial).1,(actual initial).2}) ∧
    (∃ g : Verify.F, g * FreeGroup.mk secondWord * g⁻¹ ∈
      Subgroup.closure {(actual initial).1,(actual initial).2}) := by
  rw [initial_actual]
  have p : P0 ∈ Subgroup.closure ({P0,Q0} : Set Verify.F) := Subgroup.subset_closure (by simp)
  have q : Q0 ∈ Subgroup.closure ({P0,Q0} : Set Verify.F) := Subgroup.subset_closure (by simp)
  refine ⟨⟨Verify.y^(2:ℕ),?_⟩,⟨Verify.y^(2:ℕ),?_⟩⟩
  · rw [first_conjugate]
    exact q
  · rw [second_conjugate]
    exact (Subgroup.closure ({P0,Q0} : Set Verify.F)).mul_mem q
      ((Subgroup.closure ({P0,Q0} : Set Verify.F)).inv_mem p)

end
open Lean in
run_cmd do
  for d in [``mixed_reduced,``literal_controls,``first_conjugate,``second_conjugate,``zero_history_positive] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartScalarControls
