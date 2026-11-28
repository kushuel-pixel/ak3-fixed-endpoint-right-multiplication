import AK3RestartHistorySeedSpan
import Mathlib.Algebra.Group.TypeTags.Basic

namespace AK3.RestartHistory
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.Class31Height (exponent exponent_mul exponent_inv)
open AK3.RestartCoset AK3.RestartBands
noncomputable section

theorem exp_one : expPair 1 = 0 := by
  apply Prod.ext
  · change exponent 0 1 = 0
    simp [exponent]
  · change exponent 1 1 = 0
    simp [exponent]

theorem exponent_pow (i : Fin 2) (w : Verify.F) (m : ℕ) :
    exponent i (w^m) = m • exponent i w := by
  unfold exponent
  rw [map_pow]
  rfl

theorem exponent_zpow (i : Fin 2) (w : Verify.F) (k : ℤ) :
    exponent i (w^k) = k • exponent i w := by
  unfold exponent
  rw [map_zpow]
  rfl

theorem exp_pow (w : Verify.F) (m : ℕ) : expPair (w^m) = m • expPair w :=
  Prod.ext (exponent_pow 0 w m) (exponent_pow 1 w m)

private theorem exp_x0 : exponent 0 Verify.x = 1 := by
  unfold exponent Verify.x
  rw [FreeGroup.lift_apply_of]
  rfl
private theorem exp_x1 : exponent 1 Verify.x = 0 := by
  unfold exponent Verify.x
  rw [FreeGroup.lift_apply_of]
  rfl
private theorem exp_y0 : exponent 0 Verify.y = 0 := by
  unfold exponent Verify.y
  rw [FreeGroup.lift_apply_of]
  rfl
private theorem exp_y1 : exponent 1 Verify.y = 1 := by
  unfold exponent Verify.y
  rw [FreeGroup.lift_apply_of]
  rfl

def zWord (k : ℤ) : Verify.F :=
  Verify.x*Verify.y^k*Verify.x*Verify.y^(-1:ℤ)*Verify.x⁻¹*Verify.y

theorem zWord_image (k : ℤ) : fPi (zWord k) = AK3.RestartTrace.z k := by
  simp only [zWord,AK3.RestartTrace.z,fx,fy,map_mul,map_zpow,map_inv]

theorem zWord_exponent (k : ℤ) : expPair (zWord k) = (1,k) := by
  apply Prod.ext
  · change exponent 0 (zWord k) = 1
    simp only [zWord,exponent_mul,exponent_inv,exponent_zpow,exp_x0,exp_y0,smul_zero]
    omega
  · change exponent 1 (zWord k) = k
    simp only [zWord,exponent_mul,exponent_inv,exponent_zpow,exp_x1,exp_y1,Int.zsmul_eq_mul,mul_one]
    omega

def goodSub (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J) : Subgroup Verify.F where
  carrier := {w | Good J l w}
  one_mem' := by
    change Good J l 1
    refine ⟨by rw [map_one]; exact J.one_mem,?_⟩
    rw [map_one,exp_one,map_zero]
    exact chainAt_one J _
  mul_mem' := good_mul J l
  inv_mem' := good_inv J l

theorem final_closure_good (J : Subgroup fQuot) (l : (ℤ×ℤ) →+ Chains J)
    (r : Frame) (h : pairGood J l r) (w : Verify.F)
    (hw : w∈Subgroup.closure {r.u,r.v}) : Good J l w := by
  have e : Subgroup.closure {r.u,r.v} ≤ goodSub J l := by
    refine (Subgroup.closure_le (goodSub J l)).2 ?_
    intro g hg
    have ee : g=r.u ∨ g=r.v := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg
    rcases ee with rfl | rfl
    · exact h.1
    · exact h.2
  exact e hw

theorem normalize_history_power (J : Subgroup fQuot) (hL : baseL≤J)
    (r s : Frame) (hh : History J r s)
    (hr : fPi r.u ∈ baseL) (hs : fPi r.v ∈ baseL)
    (hd : determinant (expPair r.u) (expPair r.v) = 1 ∨
          determinant (expPair r.u) (expPair r.v) = -1)
    (g : Verify.F) (k : ℤ) (m : ℕ)
    (hw : g*(zWord k)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    ∃ η : Chains J, seedSpan J η ∧
      rightMove J ((AK3.RestartTrace.z k)^m) (rightMove J (fPi g) (coset J 1)) =
        rightMove J (fPi g) (coset J 1) ∧
      chainAt J ((AK3.RestartTrace.z k)^m) (rightMove J (fPi g) (coset J 1)) = (m:ℤ) • η := by
  let A := Cbase J (fPi r.u)
  let B := Cbase J (fPi r.v)
  let l := linear (expPair r.u) (expPair r.v) A B
  have hl := linear_basis (expPair r.u) (expPair r.v) A B hd
  have initial : pairGood J l r := ⟨⟨hL hr,hl.1.symm⟩,⟨hL hs,hl.2.symm⟩⟩
  have hgood := final_closure_good J l s (history_good J l hh initial) _ hw
  let zq := (AK3.RestartTrace.z k)^m
  have proj : fPi (g*(zWord k)^m*g⁻¹) = fPi g*zq*(fPi g)⁻¹ := by
    simp only [zq,map_mul,map_pow,zWord_image,map_inv]
  have hfix : rightMove J (fPi g*zq*(fPi g)⁻¹) (coset J 1) = coset J 1 :=
    (rightPerm_base_iff J _).mpr (proj ▸ hgood.1)
  have hclose : rightMove J zq (rightMove J (fPi g) (coset J 1)) =
      rightMove J (fPi g) (coset J 1) := by
    apply (rightPerm J (fPi g)⁻¹).injective
    change rightMove J (fPi g)⁻¹ (rightMove J zq (rightMove J (fPi g) (coset J 1))) =
      rightMove J (fPi g)⁻¹ (rightMove J (fPi g) (coset J 1))
    calc
      _ = rightMove J (fPi g*zq*(fPi g)⁻¹) (coset J 1) := by rw [rightMove_mul,rightMove_mul]
      _ = coset J 1 := hfix
      _ = _ := by rw [← rightMove_mul,mul_inv_cancel,rightMove_one]
  have hchain := hgood.2
  rw [proj,exp_conj,exp_pow,zWord_exponent,map_nsmul] at hchain
  change chainAt J (fPi g*zq*(fPi g)⁻¹) (coset J 1) = m • l (1,k) at hchain
  rw [chain_closed_conjugate J (fPi g) zq (coset J 1) hclose] at hchain
  refine ⟨l (1,k),?_,hclose,?_⟩
  · exact span_add J (span_smul J _ (base_restricts_to_span J hL _ hr))
      (span_smul J _ (base_restricts_to_span J hL _ hs))
  · simpa only [natCast_zsmul] using hchain

end
open Lean in
run_cmd do
  for n in [``zWord_image,``zWord_exponent,``final_closure_good,``normalize_history_power] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartHistory
