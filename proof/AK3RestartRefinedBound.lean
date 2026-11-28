import AK3RestartRefinedWitness
import AK3RestartRefinedSpelling

namespace AK3.RestartRefined
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartHistory AK3.RestartP0 AK3.RestartBands
open Verify.AtomicSemantics
noncomputable section

private theorem positive_normalized (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (s : Frame) (hh : History J initial s) (g : Verify.F) (v : Word)
    (a b : ℤ) (m : ℕ) (he : expPair (FreeGroup.mk v) = (a,b)) (hm : 0<m)
    (mem : g * (FreeGroup.mk v)^m * g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    bound a b ≤ xCount v := by
  let w := witness J a b
  have fit := closure_fits J w s (history_fits J w hh (initial_fits J w hL)) _ mem
  let r := (FreeGroup.mk v)^m
  let q := rightMove J (fPi g) (base J)
  have hfix : rightMove J (fPi r) q = q := by
    apply (rightPerm J (fPi g)⁻¹).injective
    change rightMove J (fPi g)⁻¹ (rightMove J (fPi r) q) = rightMove J (fPi g)⁻¹ q
    have en : rightMove J (fPi (g*r*g⁻¹)) (base J) = base J :=
      (rightPerm_base_iff J _).2 fit.1
    calc
      _ = rightMove J (fPi (g*r*g⁻¹)) (base J) := by
        simp only [q,map_mul,map_inv,rightMove_mul]
      _ = base J := en
      _ = _ := by
        change base J = rightMove J (fPi g)⁻¹ (rightMove J (fPi g) (base J))
        rw [← rightMove_mul,mul_inv_cancel,rightMove_one]
  have e := fit.2
  change count J w (g*r*g⁻¹) (base J) = score J w (g*r*g⁻¹) at e
  rw [count_closed_conjugate J w g r (base J) hfix,score_conj] at e
  change count J (witness J a b) r q = score J (witness J a b) r at e
  unfold r at e
  rw [score_pow,witness_score J hL hp _ _ _ he] at e
  have lim := spelled_power_count_le J (witness J a b) (witness_bounds J a b) v m q
  rw [e] at lim
  have l := le_of_mul_le_mul_left lim (show 0 < (m:ℤ) by omega)
  omega

private theorem signed_normalized (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (s : Frame) (hh : History J initial s) (g : Verify.F) (v : Word)
    (a b n : ℤ) (he : expPair (FreeGroup.mk v) = (a,b)) (hn : n ≠ 0)
    (mem : g * (FreeGroup.mk v)^n * g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    bound a b ≤ xCount v := by
  cases n with
  | ofNat m =>
    have hm : 0 < m := by
      by_contra e
      have e0 : m=0 := by omega
      subst m
      exact hn rfl
    change g * (FreeGroup.mk v)^(m:ℤ) * g⁻¹ ∈ Subgroup.closure {s.u,s.v} at mem
    rw [zpow_natCast] at mem
    exact positive_normalized J hL hp s hh g v a b m he hm mem
  | negSucc m =>
    have invIn := (Subgroup.closure ({s.u,s.v} : Set Verify.F)).inv_mem mem
    have en : (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) := by omega
    simp only [en,zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_assoc] at invIn
    apply positive_normalized J hL hp s hh g v a b (m+1) he (by omega)
    simpa only [mul_assoc] using invIn

/-- Four-point bound for an arbitrary spelling whose nonzero power has an ambient conjugate
in the subgroup of the two actual rows of the specified co-moving history. -/
theorem pzero_history_xCount_lower (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (s : Frame) (hh : History J initial s) (g : Verify.F) (v : Word)
    (a b n : ℤ) (he : expPair (FreeGroup.mk v) = (a,b)) (hn : n ≠ 0)
    (bad : g * (FreeGroup.mk v)^n * g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    bound a b ≤ xCount v := by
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
  change s.t⁻¹ * (g * (FreeGroup.mk v)^n * g⁻¹) * (s.t⁻¹)⁻¹ ∈ K at mem
  have eq : s.t⁻¹ * (g * (FreeGroup.mk v)^n * g⁻¹) * (s.t⁻¹)⁻¹ =
      (s.t⁻¹*g) * (FreeGroup.mk v)^n * (s.t⁻¹*g)⁻¹ := by
    simp only [mul_inv_rev,inv_inv,mul_assoc]
  rw [eq] at mem
  exact signed_normalized J hL hp s hh (s.t⁻¹*g) v a b n he hn mem

end
open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``pzero_history_xCount_lower
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartRefined
