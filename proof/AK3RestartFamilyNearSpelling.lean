import AK3RestartFineHistory
import AK3RestartRefinedSpelling
import AK3RestartFineResidue

namespace AK3.RestartFine.Spelling
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartHistory AK3.RestartFamily AK3.RestartBands
open AK3.RestartFine AK3.RestartFine.Signatures Verify.AtomicSemantics
open AK3.RestartRefined (xCount spelled_power_count_le)
noncomputable section
variable (J : Subgroup fQuot) (w : Cos J → ℤ)

theorem normalized_seed_upper (b : ∀ c, -1 ≤ w c ∧ w c ≤ 1) (hL : baseL ≤ J)
    (n : ℤ) (s : Frame) (hh : History J (frame n) s) (g : Verify.F)
    (v : Word) (exp : expPair (FreeGroup.mk v) = (1,0)) (m : ℕ) (hm : 0 < m)
    (mem : g*(FreeGroup.mk v)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    count J w (P n) (coset J 1) + count J w (Q n) (coset J 1) ≤ (xCount v:ℤ) := by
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
  rw [score_pow,score_at_one_zero J w n exp] at e
  have lim := spelled_power_count_le J w b v m q
  rw [e] at lim
  exact le_of_mul_le_mul_left lim (show 0 < (m:ℤ) by omega)

theorem excludes_positive_normalized (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n : ℤ) (hb : n = -1 ∨ n = 1) (s : Frame) (hh : History J (frame n) s)
    (g : Verify.F) (v : Word) (exp : expPair (FreeGroup.mk v) = (1,0)) (small : xCount v ≤ 4) (m : ℕ) (hm : 0<m) :
    g*(FreeGroup.mk v)^m*g⁻¹ ∉ Subgroup.closure {s.u,s.v} := by
  intro mem
  obtain ⟨M,hM⟩ := near_mass J n hb
  have h := normalized_seed_upper J (weight J n M) (actual_weight_bound J n M) hL
    n s hh g v exp m hm mem
  rw [actual_weight_score J hL hp n M] at h
  omega

theorem excludes_signed_normalized (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n : ℤ) (hb : n = -1 ∨ n = 1) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (exp : expPair (FreeGroup.mk v) = (1,0)) (small : xCount v ≤ 4) (e : ℤ) (hn : e≠0) :
    g * (FreeGroup.mk v)^e * g⁻¹ ∉ Subgroup.closure {s.u,s.v} := by
  cases e with
  | ofNat m =>
    have hm : 0 < m := by
      by_contra e
      have e0 : m=0 := by omega
      subst m
      exact hn rfl
    change g * (FreeGroup.mk v)^(m:ℤ) * g⁻¹ ∉ Subgroup.closure {s.u,s.v}
    rw [zpow_natCast]
    exact excludes_positive_normalized J hL hp n hb s hh g v exp small m hm
  | negSucc m =>
    intro bad
    have invIn := (Subgroup.closure ({s.u,s.v} : Set Verify.F)).inv_mem bad
    have en : (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) := by omega
    simp only [en,zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_assoc] at invIn
    apply excludes_positive_normalized J hL hp n hb s hh g v exp small (m+1) (by omega)
    simpa only [mul_assoc] using invIn

theorem near_history_excludes_short_spelling (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n : ℤ) (hb : n = -1 ∨ n = 1) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (exp : expPair (FreeGroup.mk v) = (1,0)) (small : xCount v ≤ 4) (e : ℤ) (hn : e≠0) :
    g * (FreeGroup.mk v)^e * g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  intro bad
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
  exact excludes_signed_normalized J hL hp n hb s hh (s.t⁻¹*g) v exp small e hn mem


end
open Lean in
run_cmd do
  for d in [``normalized_seed_upper,``near_history_excludes_short_spelling] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine.Spelling
