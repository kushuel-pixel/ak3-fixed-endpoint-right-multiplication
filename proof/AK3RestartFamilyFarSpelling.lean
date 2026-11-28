import AK3RestartSpellingSigns
import AK3RestartFamilyHistory
import AK3RestartFamilyBandOne
import AK3RestartSignedTrace

namespace AK3.RestartSpelling
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartHistory AK3.RestartFamily AK3.RestartBands AK3.RestartPorts
open AK3.RestartTrace (negative_step)
open AK3.RestartRefined (xCount)
open Verify.AtomicSemantics
noncomputable section
variable (J : Subgroup fQuot)

theorem normalized_spelling_chain (hL : baseL ≤ J) (n : ℤ)
    (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v) = (1,0)) (m : ℕ)
    (mem : g*(FreeGroup.mk v)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    let c := rightMove J (fPi g) (coset J 1)
    chainAt J (fPi ((FreeGroup.mk v)^m)) c =
      (m:ℤ) • (Cbase J V0 + n • (Cbase J U-Cbase J W)) := by
  let pa := expPair (P n)
  let qa := expPair (Q n)
  let A := Cbase J (fPi (P n))
  let B := Cbase J (fPi (Q n))
  let l := linear pa qa A B
  have eb := linear_basis pa qa A B (Or.inl (determinant_all n))
  have ei := seed_images n
  have startOk : pairGood J l (frame n) :=
    ⟨⟨hL ei.1,eb.1.symm⟩,⟨hL ei.2,eb.2.symm⟩⟩
  have fit := final_closure_good J l s (history_good J l hh startOk) _ mem
  let c := rightMove J (fPi g) (coset J 1)
  let r := (FreeGroup.mk v)^m
  have proj : fPi (g*r*g⁻¹) = fPi g*fPi r*(fPi g)⁻¹ := by rw [map_mul,map_mul,map_inv]
  have hc : rightMove J (fPi r) c = c := by
    apply (rightPerm J (fPi g)⁻¹).injective
    change rightMove J (fPi g)⁻¹ (rightMove J (fPi r) c) = rightMove J (fPi g)⁻¹ c
    have en : rightMove J (fPi (g*r*g⁻¹)) (coset J 1) = coset J 1 :=
      (rightPerm_base_iff J _).2 fit.1
    calc
      _ = rightMove J (fPi (g*r*g⁻¹)) (coset J 1) := by rw [proj,rightMove_mul,rightMove_mul]
      _ = coset J 1 := en
      _ = _ := by
        change coset J 1 = rightMove J (fPi g)⁻¹ (rightMove J (fPi g) (coset J 1))
        rw [←rightMove_mul,mul_inv_cancel,rightMove_one]
  have e := fit.2
  change chainAt J (fPi (g*r*g⁻¹)) (coset J 1) = l (expPair (g*r*g⁻¹)) at e
  rw [proj,chain_closed_conjugate J (fPi g) (fPi r) (coset J 1) hc,exp_conj] at e
  change chainAt J (fPi ((FreeGroup.mk v)^m)) c = l (expPair ((FreeGroup.mk v)^m)) at e
  rw [exp_pow,hv,map_nsmul] at e
  have esum : pa+qa=(1,0) := by
    change expPair (P n)+expPair (Q n)=(1,0)
    rw [p_exp_all,q_exp_all]
    apply Prod.ext
    · change n+(1-n)=1
      omega
    · rfl
  rw [← esum,map_add,eb.1,eb.2] at e
  change chainAt J (fPi ((FreeGroup.mk v)^m)) c =
      m • (Cbase J (fPi (P n))+Cbase J (fPi (Q n))) at e
  rw [exact_seed_sum J hL] at e
  simpa only [natCast_zsmul] using e


private theorem single_bounds (i : Fin 2) (b : Bool) (c : Cos J) (k : Edges J) :
    -(negatives [(i,b)] : ℤ) ≤ chainAt J (fPi (FreeGroup.mk [(i,b)])) c k ∧
    chainAt J (fPi (FreeGroup.mk [(i,b)])) c k ≤ (positives [(i,b)] : ℤ) := by
  fin_cases i
  · cases b
    · change -(negatives [((0 : Fin 2),false)]:ℤ) ≤ chainAt J (fPi (FreeGroup.mk [((0 : Fin 2),false)])) c k ∧
        chainAt J (fPi (FreeGroup.mk [((0 : Fin 2),false)])) c k ≤ (positives [((0 : Fin 2),false)]:ℤ)
      rw [show negatives [(0,false)] = 1 by decide,show positives [(0,false)] = 0 by decide]
      change -(1:ℤ) ≤ chainAt J fx⁻¹ c k ∧ chainAt J fx⁻¹ c k ≤ 0
      rw [negative_step,Finsupp.neg_apply]
      obtain ⟨h0,h1⟩ := edge_weight_bounds J (rightMove J fx⁻¹ c) k
      omega
    · change -(negatives [((0 : Fin 2),true)]:ℤ) ≤ chainAt J (fPi (FreeGroup.mk [((0 : Fin 2),true)])) c k ∧
        chainAt J (fPi (FreeGroup.mk [((0 : Fin 2),true)])) c k ≤ (positives [((0 : Fin 2),true)]:ℤ)
      rw [show negatives [(0,true)] = 0 by decide,show positives [(0,true)] = 1 by decide]
      change -(0:ℤ) ≤ chainAt J fx c k ∧ chainAt J fx c k ≤ 1
      rw [chain_x,neg_zero]
      exact edge_weight_bounds J c k
  · cases b
    · change -(negatives [((1 : Fin 2),false)]:ℤ) ≤ chainAt J (fPi (FreeGroup.mk [((1 : Fin 2),false)])) c k ∧
        chainAt J (fPi (FreeGroup.mk [((1 : Fin 2),false)])) c k ≤ (positives [((1 : Fin 2),false)]:ℤ)
      rw [show negatives [(1,false)] = 0 by decide,show positives [(1,false)] = 0 by decide]
      change -(0:ℤ) ≤ chainAt J fy⁻¹ c k ∧ chainAt J fy⁻¹ c k ≤ 0
      rw [← zpow_neg_one,chain_yPow,Finsupp.zero_apply,neg_zero]
      exact ⟨le_refl 0,le_refl 0⟩
    · change -(negatives [((1 : Fin 2),true)]:ℤ) ≤ chainAt J (fPi (FreeGroup.mk [((1 : Fin 2),true)])) c k ∧
        chainAt J (fPi (FreeGroup.mk [((1 : Fin 2),true)])) c k ≤ (positives [((1 : Fin 2),true)]:ℤ)
      rw [show negatives [(1,true)] = 0 by decide,show positives [(1,true)] = 0 by decide]
      change -(0:ℤ) ≤ chainAt J fy c k ∧ chainAt J fy c k ≤ 0
      rw [chain_y,Finsupp.zero_apply,neg_zero]
      exact ⟨le_refl 0,le_refl 0⟩

theorem spelling_bounds (v : Word) (c : Cos J) (k : Edges J) :
    -(negatives v : ℤ) ≤ chainAt J (fPi (FreeGroup.mk v)) c k ∧
      chainAt J (fPi (FreeGroup.mk v)) c k ≤ (positives v : ℤ) := by
  induction v generalizing c with
  | nil =>
    change -(0:ℤ) ≤ chainAt J (fPi (1:Verify.F)) c k ∧ chainAt J (fPi (1:Verify.F)) c k ≤ 0
    rw [map_one,chainAt_one,Finsupp.zero_apply,neg_zero]
    exact ⟨le_refl 0,le_refl 0⟩
  | cons letter tail ih =>
    obtain ⟨i,b⟩ := letter
    have e : FreeGroup.mk ((i,b)::tail) = FreeGroup.mk [(i,b)] * FreeGroup.mk tail :=
      by rw [FreeGroup.mul_mk]; rfl
    rw [e,map_mul,chainAt_mul,Finsupp.add_apply]
    have hh := ih (rightMove J (fPi (FreeGroup.mk [(i,b)])) c)
    have hl := single_bounds J i b c k
    have ep : positives ((i,b)::tail) = positives [(i,b)] + positives tail := by
      simp only [positives,Nat.add_zero]
    have en : negatives ((i,b)::tail) = negatives [(i,b)] + negatives tail := by
      simp only [negatives,Nat.add_zero]
    rw [ep,en,Nat.cast_add,Nat.cast_add]
    omega

theorem spelling_power_bounds (v : Word) (m : ℕ) (c : Cos J) (k : Edges J) :
    -((m:ℤ)*(negatives v : ℤ)) ≤ chainAt J (fPi ((FreeGroup.mk v)^m)) c k ∧
      chainAt J (fPi ((FreeGroup.mk v)^m)) c k ≤ (m:ℤ)*(positives v : ℤ) := by
  induction m with
  | zero =>
    rw [pow_zero,map_one,chainAt_one,Finsupp.zero_apply,Int.natCast_zero,zero_mul,zero_mul,neg_zero]
    exact ⟨le_refl 0,le_refl 0⟩
  | succ m ih =>
    rw [pow_succ,map_mul,chainAt_mul,Finsupp.add_apply,Int.natCast_succ,add_mul,add_mul,one_mul,one_mul]
    have h := spelling_bounds J v (rightMove J (fPi ((FreeGroup.mk v)^m)) c) k
    omega


theorem excludes_positive_normalized (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n : ℤ) (hb : 2 ≤ n.natAbs) (s : Frame) (hh : History J (frame n) s)
    (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v) = (1,0)) (small : xCount v ≤ 4) (m : ℕ) (hm : 0<m) :
    g*(FreeGroup.mk v)^m*g⁻¹ ∉ Subgroup.closure {s.u,s.v} := by
  intro mem
  have e := congrArg (fun c : Chains J => c (bandEdge J 1))
    (normalized_spelling_chain J hL n s hh g v hv m mem)
  simp only [Finsupp.smul_apply,Int.zsmul_eq_mul] at e
  have hs := bounded_counts v hv small
  have bounds := spelling_power_bounds J v m (rightMove J (fPi g) (coset J 1)) (bandEdge J 1)
  have hb' : -(m:ℤ) ≤ chainAt J (fPi ((FreeGroup.mk v)^m))
      (rightMove J (fPi g) (coset J 1)) (bandEdge J 1) ∧
    chainAt J (fPi ((FreeGroup.mk v)^m)) (rightMove J (fPi g) (coset J 1)) (bandEdge J 1) ≤ 2*(m:ℤ) := by
    have hn : (negatives v : ℤ) ≤ 1 := by exact_mod_cast hs.2
    have hp' : (positives v : ℤ) ≤ 2 := by exact_mod_cast hs.1
    have hm' : 0 ≤ (m:ℤ) := by omega
    obtain ⟨hl,hr⟩ := bounds
    constructor
    · calc
        -(m:ℤ) = -((m:ℤ)*1) := by rw [mul_one]
        _ ≤ -((m:ℤ)*(negatives v:ℤ)) := neg_le_neg (mul_le_mul_of_nonneg_left hn hm')
        _ ≤ _ := hl
    · exact hr.trans (by rw [mul_comm (2:ℤ) (m:ℤ)]; exact mul_le_mul_of_nonneg_left hp' hm')
  clear bounds
  have h := hb'
  rw [e] at h
  let d := (Cbase J V0+n • (Cbase J U-Cbase J W)) (bandEdge J 1)
  have lo : (m:ℤ)*(-1) ≤ (m:ℤ)*d := by simpa only [mul_neg,mul_one] using h.1
  have hi : (m:ℤ)*d ≤ (m:ℤ)*2 := by rw [mul_comm (m:ℤ) 2]; exact h.2
  have pos : 0 < (m:ℤ) := by omega
  exact band1_outside J hL hp n hb
    ⟨le_of_mul_le_mul_left lo pos,le_of_mul_le_mul_left hi pos⟩

theorem excludes_signed_normalized (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n : ℤ) (hb : 2 ≤ n.natAbs) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v) = (1,0)) (small : xCount v ≤ 4) (e : ℤ) (hn : e≠0) :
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
    exact excludes_positive_normalized J hL hp n hb s hh g v hv small m hm
  | negSucc m =>
    intro bad
    have invIn := (Subgroup.closure ({s.u,s.v} : Set Verify.F)).inv_mem bad
    have en : (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) := by omega
    simp only [en,zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_assoc] at invIn
    apply excludes_positive_normalized J hL hp n hb s hh g v hv small (m+1) (by omega)
    simpa only [mul_assoc] using invIn

theorem far_history_excludes_short_spelling (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n : ℤ) (hb : 2 ≤ n.natAbs) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v) = (1,0)) (small : xCount v ≤ 4) (e : ℤ) (hn : e≠0) :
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
  exact excludes_signed_normalized J hL hp n hb s hh (s.t⁻¹*g) v hv small e hn mem

end
open Lean in
run_cmd do
  for d in [``spelling_power_bounds,``far_history_excludes_short_spelling] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSpelling
