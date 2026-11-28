import AK3RestartExitCore
import AK3RestartActualNoUnit
import AK3RestartCountSaturation

namespace AK3.RestartExit
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartBands AK3.RestartCoset AK3.RestartHistory
open AK3.RestartSaturation (mass mass_single unit_of_nonneg)
open AK3.RestartUnitTransfer (actual_seed_no_unit)
noncomputable section

private def oneColumn (η : Chains J) : (ℤ×ℤ) →+ Chains J where
  toFun p := p.1 • η
  map_zero' := zero_zsmul η
  map_add' p q := add_zsmul η p.1 q.1

private theorem xy_chain (J : Subgroup fQuot) (k : ℤ) (c : Cos J) :
    chainAt J (xY k) c=edgeWeight J c := by
  unfold xY
  rw [chainAt_mul,chain_x,chain_yPow,add_zero]

private theorem xy_positive_pow (J : Subgroup fQuot) (k : ℤ) (c : Cos J) (m : ℕ) :
    (∀ a, 0 ≤ chainAt J ((xY k)^m) c a) ∧ mass (chainAt J ((xY k)^m) c) = (m:ℤ) := by
  classical
  induction m with
  | zero => simp [chainAt_one]
  | succ m ih =>
    rw [pow_succ,chainAt_mul,xy_chain]
    constructor
    · intro e
      rw [Finsupp.add_apply]
      apply add_nonneg (ih.1 e)
      unfold edgeWeight
      by_cases h : edgeOf J (rightMove J ((xY k)^m) c)=e
      · rw [←h,Finsupp.single_eq_same]; decide
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    · rw [map_add,ih.2]
      unfold edgeWeight
      rw [mass_single]
      rfl

private theorem degree_of_power_conj (b : fQuot) (k : ℤ) (m : ℕ) :
    (degree (b*(xY k)^m*b⁻¹)).toAdd=(m:ℤ) := by
  have e : degree (b*(xY k)^m*b⁻¹)=degree b*((Multiplicative.ofAdd (1:ℤ))^m)*(degree b)⁻¹ := by
    rw [map_mul degree (b*(xY k)^m) b⁻¹,map_mul degree b ((xY k)^m),map_inv degree b,map_pow degree (xY k) m,degree_xy]
  rw [e]
  change ((degree b).toAdd + m • (1:ℤ) + -(degree b).toAdd) = _
  simp

private theorem close_at_conjugator (J : Subgroup fQuot) (b z : fQuot) (h : b*z*b⁻¹∈J) :
    rightMove J z (rightMove J b (coset J 1))=rightMove J b (coset J 1) := by
  have e : rightMove J (b*z*b⁻¹) (coset J 1)=coset J 1 :=
    (rightPerm_base_iff J _).2 h
  rw [rightMove_mul,rightMove_mul] at e
  have u : rightMove J b⁻¹ (rightMove J b (coset J 1))=coset J 1 := by
    rw [←rightMove_mul,mul_inv_cancel,rightMove_one]
  exact (rightPerm J b⁻¹).injective (e.trans u.symm)

private theorem cyclic_positive_power_no (J : Subgroup fQuot) (hL : baseL≤J) (hp : J≠⊤)
    (r s : Frame) (hist : History J r s) (hu : fPi r.u=1) (hv : fPi r.v∈baseL)
    (hx : (expPair r.v).1=1) (w : Verify.F) (hw : w∈Subgroup.closure {s.u,s.v})
    (b : fQuot) (k : ℤ) (m : ℕ) (hm : 0<m)
    (eq : fPi w=b*(xY k)^m*b⁻¹) : False := by
  classical
  let η := Cbase J (fPi r.v)
  let l := oneColumn η
  have hz : (expPair r.u).1=0 := by
    rw [←degree_word,hu,map_one]; rfl
  have good : pairGood J l r := by
    refine ⟨⟨hu.symm ▸ J.one_mem,?_⟩, ⟨hL hv,?_⟩⟩
    · change Cbase J (fPi r.u)=(expPair r.u).1 • η
      rw [hu,hz,zero_zsmul]
      exact chainAt_one J _
    · change η=(expPair r.v).1 • η
      rw [hx,one_zsmul]
  have gg := final_closure_good J l s (history_good J l hist good) w hw
  have eheight : (expPair w).1=(m:ℤ) := by
    rw [←degree_word,eq]
    exact degree_of_power_conj b k m
  have closed := close_at_conjugator J b ((xY k)^m) (eq ▸ gg.1)
  have ch := gg.2
  change chainAt J (fPi w) (coset J 1)=(expPair w).1 • η at ch
  rw [eq,eheight,chain_closed_conjugate J _ _ _ closed] at ch
  have pos := xy_positive_pow J k (rightMove J b (coset J 1)) m
  rw [ch] at pos
  have hm' : (0:ℤ)<m := by exact_mod_cast hm
  have ne : (m:ℤ)≠0 := ne_of_gt hm'
  have hη : ∀ e, 0≤η e := by
    intro e
    have u := pos.1 e
    rw [Finsupp.smul_apply,zsmul_eq_mul] at u
    exact nonneg_of_mul_nonneg_right u hm'
  have hmass : mass η=1 := by
    have u := pos.2
    rw [map_zsmul,zsmul_eq_mul] at u
    apply mul_left_cancel₀ ne
    rwa [mul_one]
  exact actual_seed_no_unit J hL hp η (base_restricts_to_span J hL _ hv)
    (unit_of_nonneg η hη hmass)

/-- The final-pair assumption is an equality only in the quotient, not in F. -/
theorem cyclic_signed_power_no (J : Subgroup fQuot) (hL : baseL≤J) (hp : J≠⊤)
    (r s : Frame) (hist : History J r s) (hu : fPi r.u=1) (hv : fPi r.v∈baseL)
    (hx : (expPair r.v).1=1) (w : Verify.F) (hw : w∈Subgroup.closure {s.u,s.v})
    (b : fQuot) (k e : ℤ) (he : e≠0) :
    fPi w≠b*(xY k)^e*b⁻¹ := by
  intro eq
  cases e with
  | ofNat m =>
    have hm : 0<m := by
      cases m with
      | zero => exact False.elim (he rfl)
      | succ n => exact Nat.zero_lt_succ n
    change fPi w=b*(xY k)^(m:ℤ)*b⁻¹ at eq
    rw [zpow_natCast] at eq
    exact cyclic_positive_power_no J hL hp r s hist hu hv hx w hw b k m hm eq
  | negSucc n =>
    have hi : fPi w⁻¹=b*(xY k)^(n+1:ℕ)*b⁻¹ := by
      rw [map_inv,eq,show (Int.negSucc n : ℤ)=-((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
      group
    exact cyclic_positive_power_no J hL hp r s hist hu hv hx _ ((Subgroup.closure _).inv_mem hw)
      b k (n+1) (by omega) hi

theorem cyclic_before_last_no (J : Subgroup fQuot) (hL : baseL≤J) (hp : J≠⊤)
    (r s : Frame) (hist : History J r s) (hu : fPi r.u=1) (hv : fPi r.v∈baseL)
    (hx : (expPair r.v).1=1) (a b : fQuot) (ns : List AK3.RestartHistory.Move) (k : ℤ) :
    basisRun ns (lastBlock (project (actual s)) a b) ≠ (1,xY k) := by
  intro ev
  obtain ⟨e,he,h⟩|⟨e,he,h⟩ :=
    before_last_pullback (project (actual s)) a b (xY k) (xy_ne_one k) ns ev
  · have q : fPi s.u=(fPi s.t)⁻¹*a⁻¹*(xY k)^e*((fPi s.t)⁻¹*a⁻¹)⁻¹ := by
      change fPi (s.t*s.u*s.t⁻¹)=_ at h
      rw [map_mul,map_mul,map_inv] at h
      calc
        _ = (fPi s.t)⁻¹*(fPi s.t*fPi s.u*(fPi s.t)⁻¹)*fPi s.t := by group
        _ = _ := by rw [h]; group
    exact cyclic_signed_power_no J hL hp r s hist hu hv hx s.u (row1_mem (s.u,s.v)) _ k e he q
  · have q : fPi s.v=(fPi s.t)⁻¹*b⁻¹*(xY k)^e*((fPi s.t)⁻¹*b⁻¹)⁻¹ := by
      change fPi (s.t*s.v*s.t⁻¹)=_ at h
      rw [map_mul,map_mul,map_inv] at h
      calc
        _ = (fPi s.t)⁻¹*(fPi s.t*fPi s.v*(fPi s.t)⁻¹)*fPi s.t := by group
        _ = _ := by rw [h]; group
    exact cyclic_signed_power_no J hL hp r s hist hu hv hx s.v (row2_mem (s.u,s.v)) _ k e he q
end
open Lean in
run_cmd do
  for d in [``cyclic_signed_power_no,``cyclic_before_last_no] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartExit
