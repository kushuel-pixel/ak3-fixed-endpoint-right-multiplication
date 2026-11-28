import AK3RestartRightCosets
import AK3RestartCosetLift
import AK3Class31Orbit
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.Single

namespace AK3.RestartCoset
open MulOpposite
open AK3.Class31Orbit (fQuot fPi fNormal fx fy f_relation)
open AK3.Class31Entry (f)
open AK3.Class31Shear (f_word)

noncomputable section

/-- Quotient by precisely the integer powers of the indicated bijection. -/
def iterateSetoid {C : Type} (p : Equiv.Perm C) : Setoid C where
  r c d := ∃ n : ℤ, (p^n) c = d
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro c
      exact ⟨0,by simp⟩
    · intro c d h
      obtain ⟨n,hn⟩ := h
      refine ⟨-n,?_⟩
      rw [← hn,zpow_neg]
      exact (p^n).symm_apply_apply c
    · intro c d e h1 h2
      obtain ⟨a,ha⟩ := h1
      obtain ⟨b,hb⟩ := h2
      exact ⟨b+a,by simpa only [zpow_add,Equiv.Perm.mul_apply,ha] using hb⟩

abbrev Cos (J : Subgroup fQuot) := RightCosets J

abbrev Edges (J : Subgroup fQuot) := Quotient (iterateSetoid (yThree (rightPerm J fy)))
abbrev Chains (J : Subgroup fQuot) := Edges J →₀ ℤ

def edgeOf (J : Subgroup fQuot) (c : Cos J) : Edges J := Quotient.mk _ c

theorem edge_same_iteration (J : Subgroup fQuot) (c d : Cos J) :
    edgeOf J c = edgeOf J d ↔ ∃ n : ℤ, ((yThree (rightPerm J fy))^n) c = d :=
  Quotient.eq

theorem edge_yThree (J : Subgroup fQuot) (c : Cos J) :
    edgeOf J (yThree (rightPerm J fy) c) = edgeOf J c :=
  ((edge_same_iteration J c _).mpr ⟨1,by simp⟩).symm

def edgeWeight (J : Subgroup fQuot) (c : Cos J) : Chains J :=
  Finsupp.single (edgeOf J c) 1

def stepX (J : Subgroup fQuot) : Equiv.Perm (Cos J × Chains J) :=
  liftX (rightPerm J fx) (edgeWeight J)

def stepY (J : Subgroup fQuot) : Equiv.Perm (Cos J × Chains J) :=
  liftY (rightPerm J fy)

private theorem rightPerm_three (J : Subgroup fQuot) (g : fQuot) :
    rightPerm J (g^(3 : ℕ)) = yThree (rightPerm J g) := by
  calc
    _ = rightPerm J ((g*g)*g) := congrArg (rightPerm J) (by simp [pow_succ])
    _ = _ := by rw [rightPerm_mul,rightPerm_mul]; rfl

private theorem rightPerm_four (J : Subgroup fQuot) (g : fQuot) :
    rightPerm J (g^(4 : ℕ)) = yFour (rightPerm J g) := by
  simpa only [yFour,rightPerm_mul,rightPerm_three] using congrArg (rightPerm J) (pow_succ g 3)

theorem yThree_is_right_y_pow_three (J : Subgroup fQuot) :
    yThree (rightPerm J fy) = rightPerm J (fy ^ (3 : ℕ)) := (rightPerm_three J fy).symm

private theorem base_relation : fy^(3 : ℕ) * fx = fx * fy^(4 : ℕ) := by
  have r : fx⁻¹ * fy^(3 : ℕ) * fx = fy^(4 : ℕ) := by simpa only [zpow_ofNat] using f_relation
  calc
    _ = fx * (fx⁻¹ * fy^(3 : ℕ) * fx) := by group
    _ = _ := congrArg (fun t => fx * t) r

theorem weighted_relation (J : Subgroup fQuot) :
    (yThree (stepY J)).trans (stepX J) = (stepX J).trans (yFour (stepY J)) := by
  have r := congrArg (rightPerm J) base_relation
  have e : (yThree (rightPerm J fy)).trans (rightPerm J fx) =
      (rightPerm J fx).trans (yFour (rightPerm J fy)) := by
    simpa only [rightPerm_mul,rightPerm_three,rightPerm_four] using r
  refine liftRelation (rightPerm J fx) (rightPerm J fy) (edgeWeight J) (fun c => congrArg (fun q : Equiv.Perm (Cos J) => q c) e) ?_
  intro c
  exact congrArg (fun k => Finsupp.single k (1 : ℤ)) (edge_yThree J c)

abbrev OppPerm (J : Subgroup fQuot) := (Equiv.Perm (Cos J × Chains J))ᵐᵒᵖ

/-- Free-group lift into opposite permutations, so products run left to right. -/
def freeChainAction (J : Subgroup fQuot) : Verify.F →* OppPerm J :=
  FreeGroup.lift fun i : Fin 2 => op (if i = 0 then stepX J else stepY J)

theorem freeChainAction_x (J : Subgroup fQuot) : freeChainAction J Verify.x = op (stepX J) := by
  change FreeGroup.lift _ (FreeGroup.of (0 : Fin 2)) = _
  rw [FreeGroup.lift_apply_of]
  rfl

theorem freeChainAction_y (J : Subgroup fQuot) : freeChainAction J Verify.y = op (stepY J) := by
  change FreeGroup.lift _ (FreeGroup.of (1 : Fin 2)) = _
  rw [FreeGroup.lift_apply_of]
  rfl

private theorem op_chrono {C : Type} (a b : Equiv.Perm C) :
    op (a.trans b) = (op a : (Equiv.Perm C)ᵐᵒᵖ) * op b := rfl

private theorem opThree {C : Type} (e : Equiv.Perm C) :
    (op e)^(3 : ℕ) = op (yThree e) := by
  calc
    _ = (op e * op e) * op e := by simp [pow_succ]
    _ = _ := rfl

private theorem opFour {C : Type} (e : Equiv.Perm C) :
    (op e)^(4 : ℕ) = op (yFour e) := by
  calc
    _ = (op e)^(3 : ℕ) * op e := pow_succ _ _
    _ = _ := by rw [opThree]; rfl

theorem relator_action_one (J : Subgroup fQuot) : freeChainAction J f = 1 := by
  have rel : (op (stepY J))^(3 : ℕ) * op (stepX J) =
      op (stepX J) * (op (stepY J))^(4 : ℕ) := by
    simpa only [op_chrono,← opThree,← opFour] using congrArg op (weighted_relation J)
  simp only [f_word,map_mul,map_pow,map_inv,freeChainAction_x,freeChainAction_y]
  calc
    _ = (op (stepX J))⁻¹ * ((op (stepY J))^(3 : ℕ) * op (stepX J)) *
      ((op (stepY J))⁻¹)^(4 : ℕ) := by group
    _ = _ := by rw [rel]; group

private theorem fNormal_killed (J : Subgroup fQuot) : fNormal ≤ (freeChainAction J).ker := by
  apply Subgroup.normalClosure_le_normal
  intro w hw
  obtain rfl : w = f := Set.mem_singleton_iff.mp hw
  exact MonoidHom.mem_ker.mpr (relator_action_one J)

def quotientChainAction (J : Subgroup fQuot) : fQuot →* OppPerm J :=
  QuotientGroup.lift fNormal (freeChainAction J) (fNormal_killed J)

theorem quotient_action_on_word (J : Subgroup fQuot) (w : Verify.F) :
    quotientChainAction J (fPi w) = freeChainAction J w := rfl

theorem same_quotient_same_chain_action (J : Subgroup fQuot) {u v : Verify.F}
    (h : fPi u = fPi v) : freeChainAction J u = freeChainAction J v := by
  rw [← quotient_action_on_word J u,← quotient_action_on_word J v,h]

end

open Lean in
run_cmd do
  for n in [``edge_same_iteration,``weighted_relation,``relator_action_one,
             ``quotient_action_on_word,``same_quotient_same_chain_action] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartCoset
