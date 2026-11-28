import AK3RestartFamilyBinding

namespace AK3.RestartHeightOne
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartHistory AK3.RestartFamily AK3.RestartBands
open Verify.AtomicSemantics
noncomputable section
variable (J : Subgroup fQuot)

def alpha (n s : ℤ) : ℤ := 1+(n-1)*s
def beta (n s : ℤ) : ℤ := 1+n*s

def eta (n s : ℤ) : Chains J :=
  Cbase J U + beta n s • ((Cbase J V0-Cbase J U)+n • (Cbase J U-Cbase J W))

theorem coefficient_basis (n s : ℤ) :
    alpha n s • expPair (P n) + beta n s • expPair (Q n) = (1,s) := by
  rw [p_exp_all,q_exp_all]
  apply Prod.ext
  · change alpha n s * n + beta n s * (1-n) = 1
    unfold alpha beta
    ring
  · change alpha n s * (-1) + beta n s * 1 = s
    unfold alpha beta
    ring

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


theorem weighted_seed_sum (hL : baseL ≤ J) (n s : ℤ) :
    alpha n s • Cbase J (fPi (P n)) + beta n s • Cbase J (fPi (Q n)) = eta J n s := by
  have hu : U ∈ J := hL (Subgroup.subset_closure (by simp))
  have hv : V0 ∈ J := hL (Subgroup.subset_closure (by simp))
  have hw : W ∈ J := hL (Subgroup.subset_closure (by simp))
  rw [p_image_all,q_image_all,Cbase_mul_fix J _ _ hv,Cbase_zpow J _ hu,Cbase_zpow J _ hw,eta]
  simp only [smul_add,smul_sub,smul_smul]
  have ce : alpha n s*n = 1-beta n s+beta n s*n := by unfold alpha beta; ring
  rw [ce,add_smul,sub_smul,one_smul,mul_neg,neg_smul]
  abel

theorem normalized_height_chain (hL : baseL ≤ J) (n : ℤ)
    (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word) (height : ℤ) (hv : expPair (FreeGroup.mk v) = (1,height)) (m : ℕ)
    (mem : g*(FreeGroup.mk v)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    let c := rightMove J (fPi g) (coset J 1)
    rightMove J (fPi ((FreeGroup.mk v)^m)) c = c ∧
      chainAt J (fPi ((FreeGroup.mk v)^m)) c = (m:ℤ) • eta J n height := by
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
  have esum : alpha n height • pa + beta n height • qa = (1,height) := by
    change alpha n height • expPair (P n)+beta n height • expPair (Q n)=(1,height)
    exact coefficient_basis n height
  rw [← esum,map_add,map_zsmul,map_zsmul,eb.1,eb.2] at e
  change chainAt J (fPi ((FreeGroup.mk v)^m)) c =
    m • (alpha n height • Cbase J (fPi (P n))+
     beta n height • Cbase J (fPi (Q n))) at e
  rw [weighted_seed_sum J hL n height] at e
  exact ⟨hc,by simpa only [natCast_zsmul] using e⟩


end
open Lean in
run_cmd do
  for d in [``coefficient_basis,``weighted_seed_sum,``normalized_height_chain] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartHeightOne
