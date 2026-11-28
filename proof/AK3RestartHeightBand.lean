import AK3RestartHeightOne
import AK3RestartFamilyFarSpelling

namespace AK3.RestartHeightOne
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartHistory AK3.RestartFamily AK3.RestartBands
open AK3.RestartSpelling (positives negatives count_eq exponent_eq spelling_power_bounds)
open AK3.RestartRefined (xCount)
open Verify.AtomicSemantics
noncomputable section
variable (J : Subgroup fQuot)

theorem height_sign_budget (v : Word) (height : ℤ) (hv : expPair (FreeGroup.mk v) = (1,height))
    (small : xCount v ≤ 3) : positives v ≤ 2 ∧ negatives v ≤ 1 := by
  have e := exponent_eq v
  rw [hv] at e
  have d := count_eq v
  change (1:ℤ) = _ at e
  omega

theorem raw_power_bounds (v : Word) (height : ℤ) (hv : expPair (FreeGroup.mk v) = (1,height))
    (small : xCount v ≤ 3) (m : ℕ) (c : Cos J) (k : Edges J) :
    -(m:ℤ) ≤ chainAt J (fPi ((FreeGroup.mk v)^m)) c k ∧
    chainAt J (fPi ((FreeGroup.mk v)^m)) c k ≤ 2*(m:ℤ) := by
  have hs := height_sign_budget v height hv small
  have hn : (negatives v : ℤ) ≤ 1 := by exact_mod_cast hs.2
  have hp : (positives v : ℤ) ≤ 2 := by exact_mod_cast hs.1
  have hm : 0 ≤ (m:ℤ) := by omega
  obtain ⟨hl,hr⟩ := spelling_power_bounds J v m c k
  constructor
  · calc
      -(m:ℤ) = -((m:ℤ)*1) := by rw [mul_one]
      _ ≤ -((m:ℤ)*(negatives v:ℤ)) := neg_le_neg (mul_le_mul_of_nonneg_left hn hm)
      _ ≤ _ := hl
  · exact hr.trans (by rw [mul_comm (2:ℤ) (m:ℤ)]; exact mul_le_mul_of_nonneg_left hp hm)

def inBand (n height : ℤ) : Prop :=
  ∀ k : Edges J, -1 ≤ eta J n height k ∧ eta J n height k ≤ 2

theorem normalized_positive_band (hL : baseL ≤ J)
    (n height : ℤ) (s : Frame) (hh : History J (frame n) s)
    (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v) = (1,height)) (small : xCount v ≤ 3)
    (m : ℕ) (hm : 0<m) (mem : g * (FreeGroup.mk v)^m * g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    inBand J n height := by
  intro k
  obtain ⟨_,e⟩ := normalized_height_chain J hL n s hh g v height hv m mem
  have ev := congrArg (fun c : Chains J => c k) e
  simp only [Finsupp.smul_apply,Int.zsmul_eq_mul] at ev
  have h := raw_power_bounds J v height hv small m (rightMove J (fPi g) (coset J 1)) k
  rw [ev] at h
  have lo : (m:ℤ)*(-1) ≤ (m:ℤ)*eta J n height k := by simpa only [mul_neg,mul_one] using h.1
  have hi : (m:ℤ)*eta J n height k ≤ (m:ℤ)*2 := by rw [mul_comm (m:ℤ) 2]; exact h.2
  have pos : 0 < (m:ℤ) := by omega
  exact ⟨le_of_mul_le_mul_left lo pos,le_of_mul_le_mul_left hi pos⟩

theorem normalized_signed_band (hL : baseL ≤ J)
    (n height : ℤ) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word)
    (hv : expPair (FreeGroup.mk v) = (1,height)) (small : xCount v ≤ 3) (e : ℤ) (hn : e≠0)
    (mem : g * (FreeGroup.mk v)^e * g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    inBand J n height := by
  cases e with
  | ofNat m =>
    have hm : 0 < m := by
      by_contra e
      have e0 : m=0 := by omega
      subst m
      exact hn rfl
    change g * (FreeGroup.mk v)^(m:ℤ) * g⁻¹ ∈ Subgroup.closure {s.u,s.v} at mem
    rw [zpow_natCast] at mem
    exact normalized_positive_band J hL n height s hh g v hv small m hm mem
  | negSucc m =>
    have invIn := (Subgroup.closure ({s.u,s.v} : Set Verify.F)).inv_mem mem
    have en : (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) := by omega
    simp only [en,zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_assoc] at invIn
    apply normalized_positive_band J hL n height s hh g v hv small (m+1) (by omega)
    simpa only [mul_assoc] using invIn

theorem actual_signed_band (hL : baseL ≤ J)
    (n height : ℤ) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word)
    (hv : expPair (FreeGroup.mk v) = (1,height)) (small : xCount v ≤ 3) (e : ℤ) (hn : e≠0)
    (bad : g * (FreeGroup.mk v)^e * g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    inBand J n height := by
  let K : Subgroup Verify.F := Subgroup.closure {s.u,s.v}
  let cv := (MulAut.conj s.t⁻¹).toMonoidHom
  have back (w : Verify.F) : cv (s.t * w * s.t⁻¹) = w := by
    change s.t⁻¹ * (s.t * w * s.t⁻¹) * (s.t⁻¹)⁻¹ = w
    rw [inv_inv,← mul_assoc s.t⁻¹ (s.t * w) s.t⁻¹,inv_mul_cancel_left,inv_mul_cancel_right]
  have inc : Subgroup.closure {(actual s).1,(actual s).2} ≤ K.comap cv := by
    apply (Subgroup.closure_le _).2
    intro w hw
    rcases (show w=(actual s).1 ∨ w=(actual s).2 by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw) with rfl | rfl
    · change cv (s.t*s.u*s.t⁻¹) ∈ K
      rw [back]
      exact Subgroup.subset_closure (by simp)
    · change cv (s.t*s.v*s.t⁻¹) ∈ K
      rw [back]
      exact Subgroup.subset_closure (by simp)
  have mem := inc bad
  change s.t⁻¹ * (g * (FreeGroup.mk v)^e * g⁻¹) * (s.t⁻¹)⁻¹ ∈ K at mem
  have eq : s.t⁻¹ * (g * (FreeGroup.mk v)^e * g⁻¹) * (s.t⁻¹)⁻¹ =
      (s.t⁻¹*g) * (FreeGroup.mk v)^e * (s.t⁻¹*g)⁻¹ := by
    simp only [mul_inv_rev,inv_inv,mul_assoc]
  rw [eq] at mem
  exact normalized_signed_band J hL n height s hh (s.t⁻¹*g) v hv small e hn mem

end
open Lean in
run_cmd do
  for d in [``height_sign_budget,``raw_power_bounds,``actual_signed_band] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartHeightOne
