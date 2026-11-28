import AK3RestartBandEndpoints
import Mathlib.Tactic.Abel

namespace AK3.RestartBands
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset
open MulOpposite
noncomputable section

theorem chain_x (J : Subgroup fQuot) (c : Cos J) : chainAt J fx c = edgeWeight J c := by
  change ((unop (quotientChainAction J (fPi Verify.x))) (c,0)).2 = _
  rw [quotient_action_on_word,freeChainAction_x]
  change 0 + edgeWeight J c = _
  exact zero_add _

theorem chain_y (J : Subgroup fQuot) (c : Cos J) : chainAt J fy c = 0 := by
  change ((unop (quotientChainAction J (fPi Verify.y))) (c,0)).2 = _
  rw [quotient_action_on_word,freeChainAction_y]
  rfl

private theorem chain_yNat (J : Subgroup fQuot) (n : ℕ) (c : Cos J) :
    chainAt J (fy^n) c = 0 := by
  induction n with
  | zero => rw [pow_zero,chainAt_one]
  | succ n ih => rw [pow_succ,chainAt_mul,ih,chain_y,add_zero]

private theorem chain_inv (J : Subgroup fQuot) (g : fQuot) (c : Cos J) :
    chainAt J g⁻¹ c = -chainAt J g (rightMove J g⁻¹ c) := by
  have e := chainAt_mul J g⁻¹ g c
  rw [inv_mul_cancel,chainAt_one] at e
  calc
    _ = chainAt J g⁻¹ c + chainAt J g (rightMove J g⁻¹ c) -
        chainAt J g (rightMove J g⁻¹ c) := by abel
    _ = _ := by rw [← e,zero_sub]

theorem chain_yPow (J : Subgroup fQuot) (n : ℤ) (c : Cos J) :
    chainAt J (fy^n) c = 0 := by
  cases n with
  | ofNat n => exact chain_yNat J n c
  | negSucc n =>
      have e : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
      rw [e,zpow_neg,chain_inv,zpow_natCast,chain_yNat,neg_zero]

def Cbase (J : Subgroup fQuot) (g : fQuot) := chainAt J g (coset J 1)
def wAt (J : Subgroup fQuot) (s : fQuot) (a : ℤ) := edgeWeight J (coset J (s * fy^a))

theorem connector_chain (J : Subgroup fQuot) (s t : fQuot) (a b : ℤ)
    (h : connector s a t b ∈ J) :
    Cbase J (connector s a t b) = Cbase J s + wAt J s a - Cbase J t := by
  let E := connector s a t b
  have e : E * (t * fy^b) = s * fy^a * fx := by unfold E connector; group
  have hc : rightMove J E (coset J 1) = coset J 1 :=
    (rightPerm_base_iff J _).mpr h
  have e' : Cbase J E + Cbase J t = Cbase J s + wAt J s a := by
    calc
      _ = Cbase J (E * (t * fy^b)) := by
        symm
        unfold Cbase
        rw [chainAt_mul,hc,chainAt_mul,chain_yPow,add_zero]
      _ = _ := by
        rw [e]
        unfold Cbase wAt
        rw [chainAt_mul,chain_x,rightMove_mk,one_mul,chainAt_mul,chain_yPow,add_zero]
  change Cbase J E = _
  rw [← e']; abel

theorem Cbase_mul_fix (J : Subgroup fQuot) (g h : fQuot) (hg : g ∈ J) :
    Cbase J (g*h) = Cbase J g + Cbase J h := by
  unfold Cbase
  have hfix : rightMove J g (coset J 1) = coset J 1 := (rightPerm_base_iff J g).mpr hg
  rw [chainAt_mul,hfix]

theorem Cbase_inv_fix (J : Subgroup fQuot) (g : fQuot) (hg : g ∈ J) :
    Cbase J g⁻¹ = -Cbase J g := by
  unfold Cbase
  have hfix : rightMove J g⁻¹ (coset J 1) = coset J 1 :=
    (rightPerm_base_iff J g⁻¹).mpr (J.inv_mem hg)
  rw [chain_inv,hfix]

theorem Cbase_yA (J : Subgroup fQuot) : Cbase J gA = 0 := chain_yPow J (-3) _

end
open Lean in
run_cmd do
  for n in [``chain_x,``chain_yPow,``connector_chain,``Cbase_mul_fix,``Cbase_inv_fix,``Cbase_yA] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartBands
