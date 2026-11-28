import AK3RestartFineHistory
import AK3RestartLastTwoLabelTrace

namespace AK3.RestartLastTwo.SlimScalar
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartHistory AK3.RestartFamily AK3.RestartScalar AK3.RestartFine AK3.RestartBands
open AK3.RestartPointLabels AK3.RestartLastTwo.LabelTrace
noncomputable section
variable (J : Subgroup fQuot)

theorem count_as_label (w : Cos J → ℤ) (g : Verify.F) (c : Cos J) :
    count J w g c = Multiplicative.toAdd
      (readLabel J (fun x => Multiplicative.ofAdd (w x)) g c) := by
  revert c
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · intro c
    rw [count_one,label_one]
    rfl
  · intro n c
    fin_cases n
    · change count J w Verify.x c = Multiplicative.toAdd
        (readLabel J (fun x => Multiplicative.ofAdd (w x)) Verify.x c)
      rw [count_x,label_x]
      rfl
    · change count J w Verify.y c = Multiplicative.toAdd
        (readLabel J (fun x => Multiplicative.ofAdd (w x)) Verify.y c)
      rw [count_y,label_y]
      rfl
  · intro a ih c
    rw [count_inv,label_inv,ih]
    rfl
  · intro a b ha hb c
    rw [count_mul,label_mul,ha,hb]
    rfl

def residualCount (w : Cos J → ℤ) (plus : Bool) : ℤ :=
  (if plus then w (departure J 0)-w (departure J 1) else w (departure J 1)-w (departure J 0))+
    w (departure J 4)+w (departure J 5)-w (departure J 6)

theorem score_residual (hL : baseL ≤ J) (w : Cos J → ℤ) (plus : Bool) (z : Verify.F)
    (hz : expPair z=(1,if plus then -1 else 1)) :
    score J w (if plus then 1 else -1) z = residualCount J w plus := by
  cases plus with
  | false =>
    have lab := p_label J (fun x => Multiplicative.ofAdd (w x)) hL (-1)
    rw [zpow_neg_one] at lab
    have e := congrArg Multiplicative.toAdd lab
    rw [← count_as_label] at e
    change count J w (P (-1)) (coset J 1) =
       (w (departure J 0) + (-w (departure J 1))) +
       (-(w (departure J 1) + ((w (departure J 4)+w (departure J 5))+(-w (departure J 6))) +
           (-w (departure J 1)))) at e
    rw [score,hz,residualCount]
    change ((1:ℤ)-(1-(-1))*1)*count J w (P (-1)) (coset J 1) +
      (1+(-1)*1)*count J w (Q (-1)) (coset J 1) = _
    rw [e]
    change _ = (w (departure J 1)-w (departure J 0))+w (departure J 4)+w (departure J 5)-w (departure J 6)
    ring
  | true =>
    have lab := p_label J (fun x => Multiplicative.ofAdd (w x)) hL 1
    rw [zpow_one] at lab
    have e := congrArg Multiplicative.toAdd lab
    rw [← count_as_label] at e
    change count J w (P 1) (coset J 1) =
       (w (departure J 0) + (-w (departure J 1))) +
       (w (departure J 1) + ((w (departure J 4)+w (departure J 5))+(-w (departure J 6))) +
         (-w (departure J 1))) at e
    rw [score,hz,residualCount]
    change ((1:ℤ)-(1-1)*(-1))*count J w (P 1) (coset J 1) +
      (1+1*(-1))*count J w (Q 1) (coset J 1) = _
    rw [e]
    change _ = (w (departure J 0)-w (departure J 1))+w (departure J 4)+w (departure J 5)-w (departure J 6)
    ring

theorem history_run (hL : baseL ≤ J) (n : ℤ) (s : Frame) (hh : History J (frame n) s)
    (w : Cos J → ℤ) (g z : Verify.F) (m : ℕ)
    (mem : g*z^m*g⁻¹ ∈ Subgroup.closure {s.u,s.v}) :
    let c := rightMove J (fPi g) (coset J 1)
    rightMove J (fPi (z^m)) c = c ∧ count J w (z^m) c = (m:ℤ)*score J w n z := by
  let c := rightMove J (fPi g) (coset J 1)
  have fit := closure_fits J w n s (history_fits J w n hh (initial_fits J w n hL)) _ mem
  have hfix : rightMove J (fPi (z^m)) c = c := by
    apply (rightPerm J (fPi g)⁻¹).injective
    change rightMove J (fPi g)⁻¹ (rightMove J (fPi (z^m)) c) = rightMove J (fPi g)⁻¹ c
    have en : rightMove J (fPi (g*z^m*g⁻¹)) (coset J 1) = coset J 1 :=
      (rightPerm_base_iff J _).2 fit.1
    calc
      _ = rightMove J (fPi (g*z^m*g⁻¹)) (coset J 1) := by simp only [c,map_mul,map_inv,rightMove_mul]
      _ = coset J 1 := en
      _ = _ := by
        change coset J 1 = rightMove J (fPi g)⁻¹ (rightMove J (fPi g) (coset J 1))
        rw [← rightMove_mul,mul_inv_cancel,rightMove_one]
  have e := fit.2
  change count J w (g*z^m*g⁻¹) (coset J 1) = score J w n (g*z^m*g⁻¹) at e
  rw [count_closed_conjugate J w g (z^m) (coset J 1) hfix,score_conj,score_pow] at e
  exact ⟨hfix,e⟩



end
open Lean in
run_cmd do
  for d in [``count_as_label,``score_residual,``history_run] do
    let as ← Lean.collectAxioms d
    unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {as}"
end AK3.RestartLastTwo.SlimScalar
