import AK3RestartFamilyBinding
import AK3RestartScalarRWord

namespace AK3.RestartFamily
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartBands AK3.RestartHistory
open AK3.RestartScalar (rWord rWord_exponent)
noncomputable section
variable (J : Subgroup fQuot)

private theorem Cbase_zpow (g : fQuot) (hg : g ∈ J) (n : ℤ) :
    Cbase J (g^n) = n • Cbase J g := by
  have nat (m : ℕ) : Cbase J (g^m) = (m:ℤ) • Cbase J g := by
    induction m with
    | zero => rw [pow_zero,show Cbase J 1=0 from chainAt_one J _,Int.natCast_zero,zero_smul]
    | succ m ih =>
      rw [pow_succ,Cbase_mul_fix J _ _ (J.pow_mem hg m),ih,Int.natCast_succ,add_zsmul,one_zsmul]
  cases n with
  | ofNat m =>
    change Cbase J (g^(m:ℤ)) = (m:ℤ) • Cbase J g
    rw [zpow_natCast,nat]
  | negSucc m =>
    rw [show Int.negSucc m=-((m+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,
      Cbase_inv_fix J _ (J.pow_mem hg (m+1)),nat,neg_smul]

theorem exact_seed_sum (hL : baseL ≤ J) (n : ℤ) :
    Cbase J (fPi (P n)) + Cbase J (fPi (Q n)) =
      Cbase J V0 + n • (Cbase J U - Cbase J W) := by
  have hu : U ∈ J := hL (Subgroup.subset_closure (by simp))
  have hv : V0 ∈ J := hL (Subgroup.subset_closure (by simp))
  have hw : W ∈ J := hL (Subgroup.subset_closure (by simp))
  rw [p_image_all,q_image_all,Cbase_mul_fix J _ _ hv,Cbase_zpow J _ hu,Cbase_zpow J _ hw,
    neg_smul,smul_sub]
  abel

theorem normalized_rWord_chain (hL : baseL ≤ J) (n : ℤ)
    (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (j : ℤ) (m : ℕ)
    (mem : g*(rWord j)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    let c := rightMove J (fPi g) (coset J 1)
    chainAt J (fPi ((rWord j)^m)) c =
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
  let r := (rWord j)^m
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
  change chainAt J (fPi ((rWord j)^m)) c = l (expPair ((rWord j)^m)) at e
  rw [exp_pow,rWord_exponent,map_nsmul] at e
  have esum : pa+qa=(1,0) := by
    change expPair (P n)+expPair (Q n)=(1,0)
    rw [p_exp_all,q_exp_all]
    apply Prod.ext
    · change n+(1-n)=1
      omega
    · rfl
  rw [← esum,map_add,eb.1,eb.2] at e
  change chainAt J (fPi ((rWord j)^m)) c =
      m • (Cbase J (fPi (P n))+Cbase J (fPi (Q n))) at e
  rw [exact_seed_sum J hL] at e
  simpa only [natCast_zsmul] using e

end
open Lean in
run_cmd do
  for d in [``exact_seed_sum,``normalized_rWord_chain] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFamily
