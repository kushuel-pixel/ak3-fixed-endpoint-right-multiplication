import AK3RestartThreeJoined
import AK3RestartFamilyAllSpelling
import AK3RestartHeightFarComplete
import AK3RestartNearNegTwoFinal
import AK3RestartLastTwoResidualComplete

namespace AK3.RestartAllLiteral
open AK3.Class31Orbit (fQuot)
open AK3.RestartBands AK3.RestartHistory AK3.RestartFamily
open Verify.AtomicSemantics
open AK3.RestartRefined (xCount)
open AK3.RestartLastTwo.LabelExclusion (rawTarget)
open AK3.RestartLastTwo.SlimChronology (rawTarget_exp)
noncomputable section

private def yNat (positive : Bool) : ℕ → Word
  | 0 => []
  | m+1 => ((1 : Fin 2),positive) :: yNat positive m

private def ySpelling (k : ℤ) : Word :=
  match k with
  | .ofNat m => yNat true m
  | .negSucc m => yNat false (m+1)

private theorem yNat_eval (positive : Bool) (m : ℕ) :
    FreeGroup.mk (yNat positive m) = (if positive then Verify.y else Verify.y⁻¹)^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : FreeGroup.mk (yNat positive (m+1)) =
        FreeGroup.mk [((1 : Fin 2),positive)] * FreeGroup.mk (yNat positive m) := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [e,ih,pow_succ']
    cases positive <;> rfl

private theorem ySpelling_eval (k : ℤ) :
    FreeGroup.mk (ySpelling k) = Verify.y^k := by
  cases k with
  | ofNat m =>
    change FreeGroup.mk (yNat true m) = Verify.y^(m:ℤ)
    rw [yNat_eval,zpow_natCast]
    rfl
  | negSucc m =>
    rw [show (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
    change FreeGroup.mk (yNat false (m+1)) = (Verify.y^(m+1:ℕ))⁻¹
    rw [yNat_eval,← inv_pow]
    rfl

private theorem count_yNat (positive : Bool) (m : ℕ) : xCount (yNat positive m)=0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (if (1:Fin 2)=0 then 1 else 0) + xCount (yNat positive m)=0
    rw [ih]
    rfl

private theorem count_ySpelling (k : ℤ) : xCount (ySpelling k)=0 := by
  cases k with
  | ofNat m => exact count_yNat true m
  | negSucc m => exact count_yNat false (m+1)

private theorem count_append (a b : Word) : xCount (a++b)=xCount a+xCount b := by
  induction a with
  | nil => simp only [List.nil_append,xCount,Nat.zero_add]
  | cons c a ih => simp only [List.cons_append,xCount,ih,Nat.add_assoc]

def literalSpelling (k p q : ℤ) : Word :=
  [((0:Fin 2),true)] ++ ySpelling k ++ [((0:Fin 2),true)] ++ ySpelling p ++
    [((0:Fin 2),false)] ++ ySpelling q

theorem literalSpelling_eval (k p q : ℤ) :
    FreeGroup.mk (literalSpelling k p q)=rawTarget k p q := by
  simp only [literalSpelling,← FreeGroup.mul_mk,ySpelling_eval]
  rfl

theorem literalSpelling_xCount (k p q : ℤ) : xCount (literalSpelling k p q)=3 := by
  simp only [literalSpelling,count_append,count_ySpelling]
  rfl

/-- Necessary for every specified history. The converse below is only at zero history. -/
theorem actual_history_classification (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n k p q : ℤ) (s : Frame) (hh : History J (frame n) s) (g : Verify.F)
    (e : ℤ) (he : e ≠ 0)
    (mem : g*(rawTarget k p q)^e*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    n=0 ∧ AK3.RestartThree.TwoCases k p q := by
  by_cases hzero : n=0
  · subst n
    rw [frame_zero] at hh
    exact ⟨rfl,AK3.RestartThree.pzero_three_classification J hL hp s hh g k p q e he mem⟩
  exfalso
  let v := literalSpelling k p q
  have eval : FreeGroup.mk v=rawTarget k p q := literalSpelling_eval k p q
  have small : xCount v ≤ 3 := Nat.le_of_eq (literalSpelling_xCount k p q)
  have hv : expPair (FreeGroup.mk v) = (1,k+p+q) := by
    rw [eval]
    exact rawTarget_exp k p q
  have vm : g*(FreeGroup.mk v)^e*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2} := by
    rwa [eval]
  by_cases hheight : k+p+q=0
  · have hsmall : xCount v ≤ 4 := by omega
    have hv0 : expPair (FreeGroup.mk v) = (1,0) := by rwa [hheight] at hv
    exact all_history_excludes_short_spelling J hL hp n s hh g v hv0 hsmall e he vm
  by_cases hn : n= -1 ∨ n=1
  · rcases AK3.RestartNearHeight.actual_near_filter_nonzero J hL hp n (k+p+q) hn hheight
      s hh g v hv small e he vm with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · exact AK3.RestartLastTwo.Residual.actual_residuals_excluded J hL hp false k p q ht s hh g e he mem
    · exact AK3.RestartLastTwo.Residual.actual_residuals_excluded J hL hp true k p q ht s hh g e he mem
  have hfar : 2 ≤ n.natAbs := by omega
  exact AK3.RestartHeightOne.all_far_heights_excluded J hL hp n (k+p+q) hfar s hh g v hv small e he vm

theorem zero_history_classification (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n k p q e : ℤ) (he : e ≠ 0) :
    (∃ g : Verify.F, g*(rawTarget k p q)^e*g⁻¹ ∈
      Subgroup.closure {(actual (frame n)).1,(actual (frame n)).2}) ↔
    n=0 ∧ AK3.RestartThree.TwoCases k p q := by
  constructor
  · rintro ⟨g,hg⟩
    exact actual_history_classification J hL hp n k p q (frame n) History.nil g e he hg
  · rintro ⟨rfl,ht⟩
    rw [frame_zero]
    exact AK3.RestartThree.pzero_three_zero_history k p q e ht

end
open Lean in
run_cmd do
  for d in [``literalSpelling_eval,``literalSpelling_xCount,``actual_history_classification,
      ``zero_history_classification] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartAllLiteral

