import AK3RestartThreePair
import AK3RestartThreeEndpoints

namespace AK3.RestartThree
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartRefined AK3.RestartHistory AK3.RestartP0 AK3.RestartPorts
open AK3.RestartBands (baseL)
noncomputable section
variable (J : Subgroup fQuot)

def TwoCases (k p q : ℤ) : Prop :=
  (k=0 ∧ p= -1 ∧ q=2) ∨ (k=0 ∧ p=3 ∧ q= -1)

theorem positive_classification (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (noMerge : vertexLine J 0=vertexLine J 1 → vertexLine J 0=vertexLine J 4 → False)
    (s : Frame) (hh : History J initial s) (g : Verify.F) (k p q : ℤ) (m : ℕ) (hm : 0<m)
    (mem : g*(target k p q)^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) : TwoCases k p q := by
  let c := rightMove J (fPi g) (base J)
  let h := k+p+q
  let n := chosenNeg J h
  obtain ⟨hs,support⟩ := uniform_support J hL hp s hh g k p q m hm mem
  have lneg : lineOf J (rightMove J fx n)=vertexLine J 1 := by
    rcases hs with hs|hs
    · dsimp only [n,h]
      rw [hs]
      change lineOf J (BZero J) = _
      exact line_B0 J hL
    · dsimp only [n,h]
      rw [hs]
      change lineOf J (BFour J) = _
      exact line_B4 J hL
  have hh0 := support 0 hm
  rw [start_zero] at hh0
  have neg : negSource J k p c = n := hh0.2.2.1
  have wrap : c = rightMove J (fy^q) n := hh0.2.2.2
  have arrival : negTarget J k p c = rightMove J fx n :=
    (neg_endpoint J k p c).symm.trans (congrArg (rightMove J fx) neg)
  have distinct : A5 J ≠ EZero J := by
    intro e
    have lAE := (line_A5 J).symm.trans ((congrArg (lineOf J) e).trans (line_E0 J))
    have qE := congrArg (fun a => lineOf J (rightMove J fx a)) e
    change lineOf J (EZero J) = lineOf J (BOne J) at qE
    have lEB := (line_E0 J).symm.trans (qE.trans (line_B1 J hL))
    exact noMerge (lAE.trans lEB) lAE
  rcases both_positive J hL hp distinct s hh g k p q m hm mem with chosen|reverse
  · have e1 : c = A5 J := chosen.1
    have e2 : second J k c = EZero J := chosen.2
    have ek : rightMove J (fy^k) (EZero J) = EZero J := by
      unfold second at e2
      rw [e1] at e2
      exact e2
    have kzero := offset_unique J hL hp _ _ ek (by rw [zpow_zero,rightMove_one] :
      rightMove J (fy^(0:ℤ)) (EZero J)=EZero J)
    have pe : rightMove J (fy^p) (BOne J) = rightMove J fx n := by
      rw [negTarget,e2] at arrival
      exact arrival
    have qe : rightMove J (fy^q) n = A5 J := wrap.symm.trans e1
    rcases hs with hs|hs
    · have nn : n = base J := by dsimp only [n,h]; rw [hs]; rfl
      rw [nn] at pe qe
      change rightMove J (fy^p) (BOne J) = BZero J at pe
      have ep : rightMove J (fy^(-1:ℤ)) (BOne J) = BZero J := by
        rw [BOne_at J hL,←rightMove_mul,←zpow_add,show (1:ℤ)+(-1)=0 by decide,zpow_zero,rightMove_one]
      exact Or.inl ⟨kzero,offset_unique J hL hp _ _ pe ep,offset_unique J hL hp _ _ qe rfl⟩
    · have nn : n = A6 J := by dsimp only [n,h]; rw [hs]; rfl
      rw [nn] at pe qe
      change rightMove J (fy^p) (BOne J) = BFour J at pe
      have ep : rightMove J (fy^(3:ℤ)) (BOne J) = BFour J := by
        rw [BOne_at J hL,BFour_at J,←rightMove_mul,←zpow_add]
        rfl
      have eq : rightMove J (fy^(-1:ℤ)) (A6 J) = A5 J := by
        unfold A6 A5
        rw [←rightMove_mul,←zpow_add]
        rfl
      exact Or.inr ⟨kzero,offset_unique J hL hp _ _ pe ep,offset_unique J hL hp _ _ qe eq⟩
  · have e1 : c = EZero J := reverse.1
    have e2 : second J k c = A5 J := reverse.2
    have ala : rightMove J (fy^k) (BOne J) = A5 J := by
      have e := e2
      unfold second at e
      rw [e1] at e
      exact e
    have laB : vertexLine J 0=vertexLine J 1 :=
      (line_A5 J).symm.trans ((congrArg (lineOf J) ala).symm.trans
        ((lineOf_yPow J _ k).trans (line_B1 J hL)))
    have alb : rightMove J (fy^p) (EZero J) = rightMove J fx n := by
      rw [negTarget,e2] at arrival
      exact arrival
    have lEB : vertexLine J 4=vertexLine J 1 :=
      (line_E0 J).symm.trans ((lineOf_yPow J _ p).symm.trans
        ((congrArg (lineOf J) alb).trans lneg))
    exact False.elim (noMerge laB (laB.trans lEB.symm))

private theorem signed_classification (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (noMerge : vertexLine J 0=vertexLine J 1 → vertexLine J 0=vertexLine J 4 → False)
    (s : Frame) (hh : History J initial s) (g : Verify.F) (k p q n : ℤ) (hn : n≠0)
    (bad : g*(target k p q)^n*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) : TwoCases k p q := by
  cases n with
  | ofNat m =>
    have hm : 0 < m := by
      by_contra e
      have e0 : m=0 := by omega
      subst m
      exact hn rfl
    change g * (target k p q)^(m:ℤ) * g⁻¹ ∈ Subgroup.closure {s.u,s.v} at bad
    rw [zpow_natCast] at bad
    exact positive_classification J hL hp noMerge s hh g k p q m hm bad
  | negSucc m =>
    have invIn := (Subgroup.closure ({s.u,s.v} : Set Verify.F)).inv_mem bad
    have en : (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) := by omega
    simp only [en,zpow_neg,zpow_natCast,mul_inv_rev,inv_inv,mul_assoc] at invIn
    apply positive_classification J hL hp noMerge s hh g k p q (m+1) (by omega)
    simpa only [mul_assoc] using invIn

theorem actual_classification_if_noMerge (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (noMerge : vertexLine J 0=vertexLine J 1 → vertexLine J 0=vertexLine J 4 → False)
    (s : Frame) (hh : History J initial s) (g : Verify.F) (k p q n : ℤ) (hn : n≠0)
    (bad : g*(target k p q)^n*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    TwoCases k p q := by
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
  change s.t⁻¹ * (g * (target k p q)^n * g⁻¹) * (s.t⁻¹)⁻¹ ∈ K at mem
  have eq : s.t⁻¹ * (g * (target k p q)^n * g⁻¹) * (s.t⁻¹)⁻¹ =
      (s.t⁻¹*g) * (target k p q)^n * (s.t⁻¹*g)⁻¹ := by
    simp only [mul_inv_rev,inv_inv,mul_assoc]
  rw [eq] at mem
  exact signed_classification J hL hp noMerge s hh (s.t⁻¹*g) k p q n hn mem

end
open Lean in
run_cmd do
  for d in [``positive_classification,``actual_classification_if_noMerge] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartThree
