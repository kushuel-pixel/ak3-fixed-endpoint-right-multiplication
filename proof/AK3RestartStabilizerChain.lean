import AK3RestartQuotientChain
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel

namespace AK3.RestartCoset
open MulOpposite
open AK3.Class31Orbit (fQuot fPi fNormal fx fy)

noncomputable section

/-- A permutation over q that acts by a translation on each chain fiber. -/
def Triangular {C A : Type} [AddGroup A] (p : Equiv.Perm (C × A)) (q : Equiv.Perm C) : Prop :=
  ∃ w : C → A, ∀ c z, p (c,z) = (q c,z + w c)

private theorem triangular_one {C A : Type} [AddGroup A] :
    Triangular (1 : Equiv.Perm (C × A)) (1 : Equiv.Perm C) :=
  ⟨fun _ => 0,by intro c z; simp⟩

private theorem triangular_inverse {C A : Type} [AddGroup A]
    {p : Equiv.Perm (C × A)} {q : Equiv.Perm C} (h : Triangular p q) :
    Triangular p.symm q.symm := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun c => -w (q.symm c),?_⟩
  intro c z
  have pre : p (q.symm c,z - w (q.symm c)) = (c,z) := by
    simpa only [Equiv.apply_symm_apply,sub_add_cancel] using hw (q.symm c) (z-w (q.symm c))
  have e := congrArg p.symm pre
  simpa only [Equiv.symm_apply_apply,sub_eq_add_neg] using e.symm

private theorem triangular_trans {C A : Type} [AddGroup A]
    {p r : Equiv.Perm (C × A)} {q s : Equiv.Perm C}
    (hp : Triangular p q) (hr : Triangular r s) :
    Triangular (p.trans r) (q.trans s) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hr
  refine ⟨fun c => u c + v (q c),?_⟩
  intro c z
  change r (p (c,z)) = (s (q c),z + (u c + v (q c)))
  rw [hu c z,hv (q c) (z+u c),add_assoc]

private theorem rightPerm_one_eq (J : Subgroup fQuot) :
    rightPerm J 1 = 1 := Equiv.ext (rightMove_one J)

private theorem rightPerm_inv_eq (J : Subgroup fQuot) (g : fQuot) :
    rightPerm J g⁻¹ = (rightPerm J g).symm := by
  apply Equiv.ext
  intro c
  rfl

theorem freeAction_triangular (J : Subgroup fQuot) (g : Verify.F) :
    Triangular (unop (freeChainAction J g)) (rightPerm J (fPi g)) := by
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · rw [map_one,map_one,rightPerm_one_eq]
    exact triangular_one
  · intro n
    fin_cases n
    · change Triangular (unop (freeChainAction J Verify.x)) (rightPerm J fx)
      rw [freeChainAction_x]
      exact ⟨edgeWeight J,fun _ _ => rfl⟩
    · change Triangular (unop (freeChainAction J Verify.y)) (rightPerm J fy)
      rw [freeChainAction_y]
      exact ⟨fun _ => 0,by intro c z; exact Prod.ext rfl (add_zero z).symm⟩
  · intro n h
    rw [map_inv,map_inv,rightPerm_inv_eq]
    exact triangular_inverse h
  · intro a b ha hb
    rw [map_mul,map_mul,rightPerm_mul]
    exact triangular_trans ha hb

theorem quotientAction_triangular (J : Subgroup fQuot) (b : fQuot) :
    Triangular (unop (quotientChainAction J b)) (rightPerm J b) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective fNormal b
  change Triangular (unop (quotientChainAction J (fPi g))) (rightPerm J (fPi g))
  rw [quotient_action_on_word]
  exact freeAction_triangular J g

def runWeighted (J : Subgroup fQuot) (b : fQuot) (s : Cos J × Chains J) :
    Cos J × Chains J := (unop (quotientChainAction J b)) s

def chainAt (J : Subgroup fQuot) (b : fQuot) (c : Cos J) : Chains J :=
  (runWeighted J b (c,0)).2

theorem runWeighted_mul (J : Subgroup fQuot) (g h : fQuot) (s : Cos J × Chains J) :
    runWeighted J (g*h) s = runWeighted J h (runWeighted J g s) := by
  unfold runWeighted
  rw [map_mul]
  rfl

theorem runWeighted_spec (J : Subgroup fQuot) (g : fQuot) (c : Cos J) (v : Chains J) :
    runWeighted J g (c,v) = (rightMove J g c,v + chainAt J g c) := by
  obtain ⟨w,hw⟩ := quotientAction_triangular J g
  have h0 : chainAt J g c = w c := by
    have e := congrArg Prod.snd (hw c 0)
    change ((unop (quotientChainAction J g)) (c,0)).2 = w c
    simpa only [zero_add] using e
  rw [h0]
  exact hw c v

theorem chainAt_one (J : Subgroup fQuot) (c : Cos J) : chainAt J 1 c = 0 := by
  unfold chainAt runWeighted
  rw [map_one]
  rfl

theorem chainAt_mul (J : Subgroup fQuot) (g h : fQuot) (c : Cos J) :
    chainAt J (g*h) c = chainAt J g c + chainAt J h (rightMove J g c) := by
  change (runWeighted J (g*h) (c,0)).2 = _
  rw [runWeighted_mul,runWeighted_spec J g c 0,runWeighted_spec J h]
  simp only [zero_add]

/-- Edge chains restrict to an additive homomorphism on the base coset stabilizer J. -/
def stabilizerChain (J : Subgroup fQuot) : Additive J →+ Chains J where
  toFun j := chainAt J (j.toMul : fQuot) (coset J 1)
  map_zero' := chainAt_one J _
  map_add' j k := by
    change chainAt J ((j.toMul : fQuot) * (k.toMul : fQuot)) (coset J 1) = _
    have e : rightMove J (j.toMul : fQuot) (coset J 1) = coset J 1 :=
      (rightPerm_base_iff J _).mpr j.toMul.property
    rw [chainAt_mul,e]

theorem chain_closed_conjugate (J : Subgroup fQuot) (g z : fQuot) (c : Cos J)
    (h : rightMove J z (rightMove J g c) = rightMove J g c) :
    chainAt J (g*z*g⁻¹) c = chainAt J z (rightMove J g c) := by
  rw [chainAt_mul,chainAt_mul,rightMove_mul,h]
  have e := chainAt_mul J g g⁻¹ c
  rw [mul_inv_cancel,chainAt_one] at e
  calc
    _ = chainAt J z (rightMove J g c) +
          (chainAt J g c + chainAt J g⁻¹ (rightMove J g c)) := by abel
    _ = _ := by rw [← e,add_zero]

end

open Lean in
run_cmd do
  for n in [``quotientAction_triangular,``chainAt_mul,``stabilizerChain,``chain_closed_conjugate] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartCoset
