import AK3RestartCoMoving
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.NatInt

namespace AK3.RestartHistory
noncomputable section

theorem nielsen_actual (r : Frame) (m : Move) :
    actual (nielsen r m) =
      (match m with
       | .leftInv => ((actual r).1⁻¹,(actual r).2)
       | .rightInv => ((actual r).1,(actual r).2⁻¹)
       | .leftRight => ((actual r).1*(actual r).2,(actual r).2)
       | .rightLeft => ((actual r).1,(actual r).2*(actual r).1)
       | .leftDiv => ((actual r).1*(actual r).2⁻¹,(actual r).2)
       | .rightDiv => ((actual r).1,(actual r).2*(actual r).1⁻¹)
       | .swap => ((actual r).2,(actual r).1)) := by
  cases m <;> apply Prod.ext <;> simp only [actual,nielsen] <;> group

def determinant (u v : ℤ×ℤ) : ℤ := u.1*v.2-u.2*v.1
def alpha (u v w : ℤ×ℤ) : ℤ := determinant u v * (v.2*w.1-v.1*w.2)
def beta (u v w : ℤ×ℤ) : ℤ := determinant u v * (u.1*w.2-u.2*w.1)

theorem unimodular_coordinates (u v w : ℤ×ℤ)
    (hD : determinant u v = 1 ∨ determinant u v = -1) :
    (alpha u v w) • u + (beta u v w) • v = w := by
  have hh : determinant u v * determinant u v = 1 := by
    rcases hD with h|h
    · rw [h]; decide
    · rw [h]; decide
  have eq1 : (alpha u v w)*u.1 + (beta u v w)*v.1 =
      (determinant u v*determinant u v)*w.1 := by
    unfold alpha beta determinant
    ring
  have eq2 : (alpha u v w)*u.2 + (beta u v w)*v.2 =
      (determinant u v*determinant u v)*w.2 := by
    unfold alpha beta determinant
    ring
  apply Prod.ext
  · change alpha u v w • u.1 + beta u v w • v.1 = w.1
    rw [Int.zsmul_eq_mul,Int.zsmul_eq_mul,eq1,hh,one_mul]
  · change alpha u v w • u.2 + beta u v w • v.2 = w.2
    rw [Int.zsmul_eq_mul,Int.zsmul_eq_mul,eq2,hh,one_mul]

theorem basis_alpha_self (u v : ℤ×ℤ) (h : determinant u v*determinant u v=1) :
    alpha u v u = 1 := by
  have e : v.2*u.1-v.1*u.2 = determinant u v := by unfold determinant; ring
  rw [alpha,e,h]
theorem basis_beta_other (u v : ℤ×ℤ) : beta u v u = 0 := by unfold beta; ring
theorem basis_alpha_other (u v : ℤ×ℤ) : alpha u v v = 0 := by unfold alpha; ring
theorem basis_beta_self (u v : ℤ×ℤ) (h : determinant u v*determinant u v=1) :
    beta u v v = 1 := by rw [beta,← determinant,h]

def linear {C : Type} [AddCommGroup C] (u v : ℤ×ℤ) (p q : C) :
    (ℤ×ℤ) →+ C where
  toFun w := alpha u v w • p + beta u v w • q
  map_zero' := by
    have ha : alpha u v 0 = 0 := by change determinant u v * (v.2*0-v.1*0)=0; ring
    have hb : beta u v 0 = 0 := by change determinant u v * (u.1*0-u.2*0)=0; ring
    rw [ha,hb,zero_smul,zero_smul,add_zero]
  map_add' := by
    intro a b
    have ha : alpha u v (a+b) = alpha u v a+alpha u v b := by
      change determinant u v * (v.2*(a.1+b.1)-v.1*(a.2+b.2)) =
        determinant u v*(v.2*a.1-v.1*a.2)+determinant u v*(v.2*b.1-v.1*b.2)
      ring
    have hb : beta u v (a+b) = beta u v a+beta u v b := by
      change determinant u v * (u.1*(a.2+b.2)-u.2*(a.1+b.1)) =
        determinant u v*(u.1*a.2-u.2*a.1)+determinant u v*(u.1*b.2-u.2*b.1)
      ring
    rw [ha,hb,add_smul,add_smul]
    abel

theorem linear_basis {C : Type} [AddCommGroup C] (u v : ℤ×ℤ) (p q : C)
    (hD : determinant u v = 1 ∨ determinant u v = -1) :
    linear u v p q u = p ∧ linear u v p q v = q := by
  have hh : determinant u v * determinant u v = 1 := by
    rcases hD with h|h
    · rw [h]; decide
    · rw [h]; decide
  constructor
  · change alpha u v u • p + beta u v u • q = p
    rw [basis_alpha_self u v hh,basis_beta_other,one_smul,zero_smul,add_zero]
  · change alpha u v v • p + beta u v v • q = q
    rw [basis_alpha_other,basis_beta_self u v hh,zero_smul,one_smul,zero_add]

end
open Lean in
run_cmd do
  for n in [``unimodular_coordinates,``linear_basis,``nielsen_actual] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartHistory
