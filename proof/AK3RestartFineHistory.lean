import AK3RestartFamilyBinding
import AK3RestartScalarAction

namespace AK3.RestartFine
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartHistory AK3.RestartFamily AK3.RestartBands
noncomputable section

abbrev base (J : Subgroup fQuot) : Cos J := coset J 1

variable (J : Subgroup fQuot) (w : Cos J → ℤ) (n : ℤ)

def score (a : Verify.F) : ℤ :=
  ((expPair a).1 - (1-n)*(expPair a).2) * count J w (P n) (base J) +
    ((expPair a).1+n*(expPair a).2) * count J w (Q n) (base J)

theorem score_mul (u v : Verify.F) : score J w n (u*v) = score J w n u + score J w n v := by
  unfold score
  rw [exp_mul]
  change (((expPair u).1 + (expPair v).1) - (1-n)*((expPair u).2 + (expPair v).2)) * _ +
    (((expPair u).1 + (expPair v).1)+n*((expPair u).2 + (expPair v).2))* _ = _
  ring

theorem score_inv (u : Verify.F) : score J w n u⁻¹ = -score J w n u := by
  unfold score
  rw [exp_inv]
  change (-(expPair u).1 - (1-n)*(-(expPair u).2)) * _ + (-(expPair u).1+n*(-(expPair u).2)) * _ = _
  ring

theorem score_conj (g u : Verify.F) : score J w n (g*u*g⁻¹) = score J w n u := by
  unfold score
  rw [exp_conj]

theorem score_pow (u : Verify.F) (m : ℕ) : score J w n (u^m) = (m:ℤ)*score J w n u := by
  induction m with
  | zero => rw [pow_zero,Int.natCast_zero,zero_mul,score,exp_one]; simp
  | succ k ih => rw [pow_succ,score_mul,ih,Int.natCast_succ,add_mul,one_mul]

def Fits (a : Verify.F) : Prop := fPi a ∈ J ∧ count J w a (base J) = score J w n a

private theorem fixes {w : Verify.F} (h : fPi w ∈ J) :
    rightMove J (fPi w) (base J) = base J := (rightPerm_base_iff J _).2 h

private theorem fits_mul {a b : Verify.F} (ha : Fits J w n a) (hb : Fits J w n b) : Fits J w n (a*b) := by
  refine ⟨by rw [map_mul]; exact J.mul_mem ha.1 hb.1,?_⟩
  rw [count_mul,fixes J ha.1,ha.2,hb.2,score_mul]

private theorem fits_inv {a : Verify.F} (ha : Fits J w n a) : Fits J w n a⁻¹ := by
  have h : fPi a⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem ha.1
  have e := fixes J h
  rw [map_inv] at e
  refine ⟨h,?_⟩
  rw [count_inv,e,ha.2,score_inv]

private theorem fits_conj {d a : Verify.F} (hd : fPi d ∈ J) (ha : Fits J w n a) : Fits J w n (d*a*d⁻¹) := by
  refine ⟨by rw [map_mul,map_mul,map_inv]; exact J.mul_mem (J.mul_mem hd ha.1) (J.inv_mem hd),?_⟩
  have h : rightMove J (fPi a) (rightMove J (fPi d) (base J)) = rightMove J (fPi d) (base J) := by
    rw [fixes J hd,fixes J ha.1]
  rw [count_closed_conjugate J w d a (base J) h,fixes J hd,ha.2,score_conj]

private theorem nielsen_fits (r : Frame) (m : Move) (h : Fits J w n r.u ∧ Fits J w n r.v) :
    Fits J w n (nielsen r m).u ∧ Fits J w n (nielsen r m).v := by
  cases m
  · exact ⟨fits_inv J w n h.1,h.2⟩
  · exact ⟨h.1,fits_inv J w n h.2⟩
  · exact ⟨fits_mul J w n h.1 h.2,h.2⟩
  · exact ⟨h.1,fits_mul J w n h.2 h.1⟩
  · exact ⟨fits_mul J w n h.1 (fits_inv J w n h.2),h.2⟩
  · exact ⟨h.1,fits_mul J w n h.2 (fits_inv J w n h.1)⟩
  · exact ⟨h.2,h.1⟩

theorem history_fits {r s : Frame} (h : History J r s) (hr : Fits J w n r.u ∧ Fits J w n r.v) :
    Fits J w n s.u ∧ Fits J w n s.v := by
  induction h with
  | nil => exact hr
  | snoc _ hs ih =>
    cases hs with
    | nl m => exact nielsen_fits J w n _ m ih
    | cc _ _ hd => exact ⟨ih.1,fits_conj J w n hd ih.2⟩

private def fitSub : Subgroup Verify.F where
  carrier := {a | Fits J w n a}
  one_mem' := by
    change Fits J w n 1
    refine ⟨by rw [map_one]; exact J.one_mem,?_⟩
    rw [count_one,score,exp_one]
    simp
  mul_mem' := fits_mul J w n
  inv_mem' := fits_inv J w n

theorem closure_fits (s : Frame) (hs : Fits J w n s.u ∧ Fits J w n s.v) (a : Verify.F)
    (hw : a ∈ Subgroup.closure {s.u,s.v}) : Fits J w n a := by
  have e : Subgroup.closure {s.u,s.v} ≤ fitSub J w n := by
    refine (Subgroup.closure_le (fitSub J w n)).2 ?_
    intro t ht
    rcases (show t=s.u ∨ t=s.v by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht) with rfl | rfl
    · exact hs.1
    · exact hs.2
  exact e hw

theorem initial_fits (hL : baseL ≤ J) :
    Fits J w n (frame n).u ∧ Fits J w n (frame n).v := by
  have hi := seed_images n
  refine ⟨⟨hL hi.1,?_⟩,⟨hL hi.2,?_⟩⟩
  · change count J w (P n) (base J) = score J w n (P n)
    rw [score,p_exp_all]
    change _ = (n-(1-n)*(-1)) * count J w (P n) (base J) + (n+n*(-1)) * count J w (Q n) (base J)
    ring
  · change count J w (Q n) (base J) = score J w n (Q n)
    rw [score,q_exp_all]
    change _ = (1-n-(1-n)*1) * count J w (P n) (base J) + (1-n+n*1) * count J w (Q n) (base J)
    ring

theorem score_at_one_zero {a : Verify.F} (he : expPair a = (1,0)) :
    score J w n a = count J w (P n) (base J) + count J w (Q n) (base J) := by
  rw [score,he]
  change (1-(1-n)*0)*_+(1+n*0)*_ = _
  ring

end
open Lean in
run_cmd do
  for d in [``score_pow,``history_fits,``closure_fits,``initial_fits,``score_at_one_zero] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine

