import AK3RestartLastTwoSlimScalar
import AK3RestartLastTwoSlimChronology
import AK3RestartLastTwoOrbitsArithmetic

namespace AK3.RestartLastTwo.Residual
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine AK3.RestartFamily AK3.RestartHistory AK3.RestartScalar
open AK3.RestartLastTwo AK3.RestartLastTwo.SlimScalar AK3.RestartLastTwo.SlimChronology AK3.RestartLastTwo.LabelExclusion
noncomputable section
variable (J : Subgroup fQuot)

private def splitWeight (b e : Fin 10) (c : Cos J) : ℤ := by
  classical
  exact if c=departure J b ∨ c=departure J e then -1 else 1

private theorem split_bounds (b e : Fin 10) (q : Cos J) :
    -1 ≤ splitWeight J b e q ∧ splitWeight J b e q ≤ 1 := by
  classical
  unfold splitWeight
  split <;> decide

private theorem neg_left (b e : Fin 10) : splitWeight J b e (departure J b) = -1 := by
  classical
  unfold splitWeight
  exact ite_eq_left (Or.inl rfl)

private theorem neg_right (b e : Fin 10) : splitWeight J b e (departure J e) = -1 := by
  classical
  unfold splitWeight
  exact ite_eq_left (Or.inr rfl)

private theorem pos_if {b e i : Fin 10} (hb : departure J i ≠ departure J b) (he : departure J i ≠ departure J e) :
    splitWeight J b e (departure J i) = 1 := by
  classical
  unfold splitWeight
  exact ite_eq_right (fun h => h.elim hb he)

private theorem plus_forces_db (hL : baseL ≤ J) (hp : J ≠ ⊤) (h : ∀ w : Cos J → ℤ, (∀ q,-1≤w q ∧ w q≤1) → residualCount J w true ≤ 3) :
    departure J 5 = departure J 1 := by
  by_contra hn
  have b := h (splitWeight J 1 6) (split_bounds J 1 6)
  rw [residualCount,ite_eq_left rfl,
    pos_if J (ne_ab J hL hp) (ne_ae J hL hp),
    neg_left J 1 6,
    pos_if J (ne_cb J hL hp) (ne_ce J hL hp),
    pos_if J hn (ne_de J hL hp),
    neg_right J 1 6] at b
  omega

private theorem minus_forces_da (hL : baseL ≤ J) (hp : J ≠ ⊤) (h : ∀ w : Cos J → ℤ, (∀ q,-1≤w q ∧ w q≤1) → residualCount J w false ≤ 3) :
    departure J 5 = departure J 0 := by
  by_contra hn
  have b := h (splitWeight J 0 6) (split_bounds J 0 6)
  rw [residualCount,ite_eq_right Bool.false_ne_true,neg_left J 0 6,
    pos_if J (Ne.symm (ne_ab J hL hp)) (ne_be J hL hp),
    pos_if J (ne_ca J hL hp) (ne_ce J hL hp),
    pos_if J hn (ne_de J hL hp),
    neg_right J 0 6] at b
  omega


private theorem point_line (v : Fin 6) (a : ℤ) : lineOf J (point J v a)=vertexLine J v := by
  have e := lineOf_yPow J (point J v 0) a
  rw [point_shift,zero_add] at e
  simpa only [point,vertexLine,zpow_zero,mul_one] using e

private theorem normalized_positive (k p q : ℤ) (s : Frame) (g : Verify.F)
    (e : ℤ) (he : e ≠ 0)
    (bad : g*(rawTarget k p q)^e*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    ∃ m : ℕ, 0 < m ∧ (s.t⁻¹*g)*(rawTarget k p q)^m*(s.t⁻¹*g)⁻¹ ∈ Subgroup.closure {s.u,s.v} := by
  let K : Subgroup Verify.F := Subgroup.closure {s.u,s.v}
  let cv := (MulAut.conj s.t⁻¹).toMonoidHom
  have back (z : Verify.F) : cv (s.t * z * s.t⁻¹) = z := by
    change s.t⁻¹ * (s.t * z * s.t⁻¹) * (s.t⁻¹)⁻¹ = z
    rw [inv_inv,← mul_assoc s.t⁻¹ (s.t * z) s.t⁻¹,inv_mul_cancel_left,inv_mul_cancel_right]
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
  change s.t⁻¹ * (g * (rawTarget k p q)^e * g⁻¹) * (s.t⁻¹)⁻¹ ∈ K at mem
  have eq : s.t⁻¹ * (g * (rawTarget k p q)^e * g⁻¹) * (s.t⁻¹)⁻¹ =
      (s.t⁻¹*g) * (rawTarget k p q)^e * (s.t⁻¹*g)⁻¹ := by
    simp only [mul_inv_rev,inv_inv,mul_assoc]
  rw [eq] at mem
  cases e with
  | ofNat m =>
    have hm : 0<m := by
      by_contra hn
      have h₀ : m=0 := by omega
      subst m
      exact he rfl
    change (s.t⁻¹*g)*(rawTarget k p q)^(m:ℤ)*(s.t⁻¹*g)⁻¹ ∈ K at mem
    rw [zpow_natCast] at mem
    exact ⟨m,hm,mem⟩
  | negSucc m =>
    have im := K.inv_mem mem
    simp only [show (Int.negSucc m:ℤ)=-((m+1:ℕ):ℤ) by omega,
      zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_assoc] at im
    refine ⟨m+1,by omega,?_⟩
    simpa only [mul_assoc,mul_inv_rev,inv_inv] using im

theorem actual_residuals_excluded (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (plus : Bool) (k p q : ℤ) (height : k+p+q=(if plus then -1 else 1))
    (s : Frame) (hh : History J (frame (if plus then 1 else -1)) s)
    (g : Verify.F) (e : ℤ) (he : e ≠ 0) :
    g*(rawTarget k p q)^e*g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  intro bad
  obtain ⟨m,hm,mem⟩ := normalized_positive k p q s g e he bad
  let c := rightMove J (fPi (s.t⁻¹*g)) (coset J 1)
  have hz : expPair (rawTarget k p q) = (1,if plus then -1 else 1) :=
    (rawTarget_exp k p q).trans (congrArg (Prod.mk 1) height)
  have hrun (w : Cos J → ℤ) :=
    history_run J hL (if plus then 1 else -1) s hh w (s.t⁻¹*g) (rawTarget k p q) m mem
  have cl : rightMove J (fPi ((rawTarget k p q)^m)) c=c := (hrun fun _ => 0).1
  have hcount (w : Cos J → ℤ) :
      count J w ((rawTarget k p q)^m) c=(m:ℤ)*residualCount J w plus := by
    have z := (hrun w).2
    rw [score_residual J hL w plus _ hz] at z
    exact z
  have lim (w : Cos J → ℤ) (hw : ∀ x,-1≤w x ∧ w x≤1) : residualCount J w plus ≤ 3 := by
    have z := power_upper J w hw k p q c m
    rw [hcount,mul_comm (3:ℤ)] at z
    exact le_of_mul_le_mul_left z (by omega)
  cases plus
  · have can := minus_forces_da J hL hp lim
    have dis := minus_ab_separate_arithmetic J hL hp can
    have sep : lineOf J (departure J 1) ≠ lineOf J (departure J 6) := by
      change lineOf J (point J 0 3) ≠ lineOf J (point J 1 (-5))
      rwa [point_line,point_line]
    obtain ⟨first,sec,neg,wrap⟩ := ordered_from_counts J k p q c (departure J 1) (departure J 4) (departure J 6)
      (Ne.symm (ne_cb J hL hp)) (ne_be J hL hp) (ne_ce J hL hp) sep m hm cl (by
        intro w
        rw [hcount,residualCount,ite_eq_right Bool.false_ne_true,can]
        ring)
    exact actual_target_of_order J hL hp dis false can k p q s hh g e he first sec neg wrap bad
  · have can := plus_forces_db J hL hp lim
    have dis := plus_ab_separate_arithmetic J hL hp can
    have sep : lineOf J (departure J 0) ≠ lineOf J (departure J 6) := by
      change lineOf J (point J 0 6) ≠ lineOf J (point J 1 (-5))
      rwa [point_line,point_line]
    obtain ⟨first,sec,neg,wrap⟩ := ordered_from_counts J k p q c (departure J 0) (departure J 4) (departure J 6)
      (Ne.symm (ne_ca J hL hp)) (ne_ae J hL hp) (ne_ce J hL hp) sep m hm cl (by
        intro w
        rw [hcount,residualCount,ite_eq_left rfl,can]
        ring)
    exact actual_target_of_order J hL hp dis true can k p q s hh g e he first sec neg wrap bad

end
open Lean in
run_cmd do
  let as ← Lean.collectAxioms ``actual_residuals_excluded
  unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {as}"
end AK3.RestartLastTwo.Residual
