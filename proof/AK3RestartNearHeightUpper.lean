import AK3RestartFineHistory
import AK3RestartRefinedSpelling
import AK3RestartNearHeightTrace

namespace AK3.RestartNearHeight
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartHistory AK3.RestartFamily AK3.RestartBands
open AK3.RestartFine Verify.AtomicSemantics
open AK3.RestartRefined (xCount spelled_power_count_le)
noncomputable section
variable (J : Subgroup fQuot) (w : Cos J → ℤ)

def scalarValue (n height : ℤ) : ℤ :=
  AK3.RestartHeightOne.alpha n height*count J w (P n) (coset J 1)+AK3.RestartHeightOne.beta n height*count J w (Q n) (coset J 1)

theorem normalized_seed_upper (b : ∀ c, -1 ≤ w c ∧ w c ≤ 1) (hL : baseL ≤ J)
    (n : ℤ) (s : Frame) (hh : History J (frame n) s) (g : Verify.F)
    (v : Word) (height : ℤ) (exp : expPair (FreeGroup.mk v) = (1,height)) (m : ℕ) (hm : 0 < m)
    (mem : g*(FreeGroup.mk v)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    scalarValue J w n height ≤ (xCount v:ℤ) := by
  have fit := closure_fits J w n s (history_fits J w n hh (initial_fits J w n hL)) _ mem
  let r := (FreeGroup.mk v)^m
  let q := rightMove J (fPi g) (coset J 1)
  have hfix : rightMove J (fPi r) q = q := by
    apply (rightPerm J (fPi g)⁻¹).injective
    change rightMove J (fPi g)⁻¹ (rightMove J (fPi r) q) = rightMove J (fPi g)⁻¹ q
    have en : rightMove J (fPi (g*r*g⁻¹)) (coset J 1) = coset J 1 :=
      (rightPerm_base_iff J _).2 fit.1
    calc
      _ = rightMove J (fPi (g*r*g⁻¹)) (coset J 1) := by
        simp only [q,map_mul,map_inv,rightMove_mul]
      _ = coset J 1 := en
      _ = _ := by
        change coset J 1 = rightMove J (fPi g)⁻¹ (rightMove J (fPi g) (coset J 1))
        rw [← rightMove_mul,mul_inv_cancel,rightMove_one]
  have e := fit.2
  change count J w (g*r*g⁻¹) (coset J 1) = score J w n (g*r*g⁻¹) at e
  rw [count_closed_conjugate J w g r (coset J 1) hfix,score_conj] at e
  unfold r at e
  have ec : score J w n (FreeGroup.mk v) = scalarValue J w n height := by
    rw [score,exp,scalarValue]
    unfold AK3.RestartHeightOne.alpha AK3.RestartHeightOne.beta
    change ((1:ℤ)-(1-n)*height)*count J w (P n) (coset J 1) +
      (1+n*height)*count J w (Q n) (coset J 1) = _
    ring
  rw [score_pow,ec] at e
  have lim := spelled_power_count_le J w b v m q
  rw [e] at lim
  exact le_of_mul_le_mul_left lim (show 0 < (m:ℤ) by omega)


theorem normalized_signed_upper (J : Subgroup fQuot) (w : Cos J → ℤ) (b : ∀ c, -1 ≤ w c ∧ w c ≤ 1) (hL : baseL ≤ J)
    (n height : ℤ) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (exp : expPair (FreeGroup.mk v) = (1,height)) (e : ℤ) (hn : e≠0)
    (bad : g * (FreeGroup.mk v)^e * g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    scalarValue J w n height ≤ (xCount v:ℤ) := by
  cases e with
  | ofNat m =>
    have hm : 0 < m := by
      by_contra e
      have e0 : m=0 := by omega
      subst m
      exact hn rfl
    change g * (FreeGroup.mk v)^(m:ℤ) * g⁻¹ ∈ Subgroup.closure {s.u,s.v} at bad
    rw [zpow_natCast] at bad
    exact normalized_seed_upper J w b hL n s hh g v height exp m hm bad
  | negSucc m =>
    have invIn := (Subgroup.closure ({s.u,s.v} : Set Verify.F)).inv_mem bad
    have en : (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) := by omega
    simp only [en,zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_assoc] at invIn
    apply normalized_seed_upper J w b hL n s hh g v height exp (m+1) (by omega)
    simpa only [mul_assoc] using invIn

theorem actual_signed_upper (J : Subgroup fQuot) (w : Cos J → ℤ) (b : ∀ c, -1 ≤ w c ∧ w c ≤ 1) (hL : baseL ≤ J)
    (n height : ℤ) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (exp : expPair (FreeGroup.mk v) = (1,height)) (e : ℤ) (hn : e≠0)
    (bad : g * (FreeGroup.mk v)^e * g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    scalarValue J w n height ≤ (xCount v:ℤ) := by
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
  exact normalized_signed_upper J w b hL n height s hh (s.t⁻¹*g) v exp e hn mem


end
open Lean in
run_cmd do
  for d in [``normalized_seed_upper,``actual_signed_upper] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
