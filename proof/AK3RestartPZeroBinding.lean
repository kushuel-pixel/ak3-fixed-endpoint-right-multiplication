import AK3RestartHistoryPower

namespace AK3.RestartP0
open AK3.Class31Orbit AK3.Class31Shear AK3.Class31Entry AK3.RestartBands AK3.RestartHistory
open Verify.AtomicSemantics Verify.ReducedWords
noncomputable section

def pRaw : Word := [xLetter,XLetter,yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,XLetter]
def qRaw : Word := [YLetter,YLetter,YLetter,yLetter,yLetter,yLetter,yLetter,yLetter,xLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter,XLetter,xLetter,yLetter,yLetter,yLetter,yLetter,XLetter,YLetter,YLetter,YLetter,xLetter,XLetter,yLetter,yLetter,yLetter]
def pReduced : Word := [yLetter,yLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,XLetter]
def qReduced : Word := [yLetter,yLetter,xLetter,xLetter,YLetter,XLetter]

def P0 : Verify.F := FreeGroup.mk pRaw
def Q0 : Verify.F := FreeGroup.mk qRaw

theorem p_formula : P0 = Verify.x * f * Verify.x⁻¹ := rfl

theorem q_formula : Q0 =
    (Verify.y⁻¹)^(3:ℕ) * (Verify.y^(5:ℕ) * Verify.x^(2:ℕ) * (Verify.y⁻¹)^(5:ℕ) * Verify.x⁻¹) *
      P0⁻¹ * Verify.y^(3:ℕ) := by
  rw [p_formula,f_word]
  rfl

theorem reduced_pair :
    (FreeGroup.toWord P0, FreeGroup.toWord Q0) = (pReduced,qReduced) := by
  unfold P0 Q0
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk]
  decide +kernel

theorem p_image : fPi P0 = 1 := by
  have hf : fPi f = 1 := (QuotientGroup.eq_one_iff f).2
    (Subgroup.subset_normalClosure (Set.mem_singleton f))
  rw [p_formula]
  simp only [map_mul,map_inv,hf,mul_one,mul_inv_cancel]

theorem q_image : fPi Q0 = V0 := by
  rw [q_formula]
  simp only [map_mul,map_pow,map_inv,p_image,inv_one,mul_one]
  change (fy⁻¹)^(3:ℕ) * (fy^(5:ℕ) * fx^(2:ℕ) * (fy⁻¹)^(5:ℕ) * fx⁻¹) * fy^(3:ℕ) = V0
  unfold V0
  group

theorem p_exp : expPair P0 = (0,-1) := by
  apply Prod.ext <;>
    unfold expPair P0 AK3.Class31Height.exponent <;> rw [FreeGroup.lift_mk] <;> rfl

theorem q_exp : expPair Q0 = (1,1) := by
  apply Prod.ext <;>
    unfold expPair Q0 AK3.Class31Height.exponent <;> rw [FreeGroup.lift_mk] <;> rfl

theorem det_one : determinant (expPair P0) (expPair Q0) = 1 := by
  rw [p_exp,q_exp]
  decide +kernel

def initial : Frame := ⟨1,P0,Q0⟩

theorem initial_actual : actual initial = (P0,Q0) := by
  simp only [actual,initial,one_mul,inv_one,mul_one]

theorem initial_images : fPi initial.u ∈ baseL ∧ fPi initial.v ∈ baseL := by
  change fPi P0 ∈ baseL ∧ fPi Q0 ∈ baseL
  rw [p_image,q_image]
  exact ⟨baseL.one_mem, Subgroup.subset_closure (by simp)⟩

end
open Lean in
run_cmd do
  for d in [``p_formula,``q_formula,``reduced_pair,``p_image,``q_image,``p_exp,``q_exp,
      ``det_one,``initial_actual,``initial_images] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartP0
