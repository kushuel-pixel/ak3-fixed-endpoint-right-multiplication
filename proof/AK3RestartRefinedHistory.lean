import AK3RestartScalarSeeds

namespace AK3.RestartRefined
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartHistory AK3.RestartP0
noncomputable section

variable (J : Subgroup fQuot) (w : Cos J → ℤ)

def score (a : Verify.F) : ℤ :=
  ((expPair a).1 - (expPair a).2) * count J w P0 (base J) +
    (expPair a).1 * count J w Q0 (base J)

theorem score_mul (u v : Verify.F) : score J w (u*v) = score J w u + score J w v := by
  unfold score
  rw [exp_mul]
  change (((expPair u).1 + (expPair v).1) - ((expPair u).2 + (expPair v).2)) * _ +
    ((expPair u).1 + (expPair v).1) * _ = _
  ring

theorem score_inv (u : Verify.F) : score J w u⁻¹ = -score J w u := by
  unfold score
  rw [exp_inv]
  change (-(expPair u).1 - (-(expPair u).2)) * _ + (-(expPair u).1) * _ = _
  ring

theorem score_conj (g u : Verify.F) : score J w (g*u*g⁻¹) = score J w u := by
  unfold score
  rw [exp_conj]

theorem score_pow (u : Verify.F) (m : ℕ) : score J w (u^m) = (m:ℤ)*score J w u := by
  induction m with
  | zero => rw [pow_zero,Int.natCast_zero,zero_mul,score,exp_one]; simp
  | succ n ih => rw [pow_succ,score_mul,ih,Int.natCast_succ,add_mul,one_mul]

def Fits (a : Verify.F) : Prop := fPi a ∈ J ∧ count J w a (base J) = score J w a

private theorem fixes {w : Verify.F} (h : fPi w ∈ J) :
    rightMove J (fPi w) (base J) = base J := (rightPerm_base_iff J _).2 h

private theorem fits_mul {a b : Verify.F} (ha : Fits J w a) (hb : Fits J w b) : Fits J w (a*b) := by
  refine ⟨by rw [map_mul]; exact J.mul_mem ha.1 hb.1,?_⟩
  rw [count_mul,fixes J ha.1,ha.2,hb.2,score_mul]

private theorem fits_inv {a : Verify.F} (ha : Fits J w a) : Fits J w a⁻¹ := by
  have h : fPi a⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem ha.1
  have e := fixes J h
  rw [map_inv] at e
  refine ⟨h,?_⟩
  rw [count_inv,e,ha.2,score_inv]

private theorem fits_conj {d a : Verify.F} (hd : fPi d ∈ J) (ha : Fits J w a) : Fits J w (d*a*d⁻¹) := by
  refine ⟨by rw [map_mul,map_mul,map_inv]; exact J.mul_mem (J.mul_mem hd ha.1) (J.inv_mem hd),?_⟩
  have h : rightMove J (fPi a) (rightMove J (fPi d) (base J)) = rightMove J (fPi d) (base J) := by
    rw [fixes J hd,fixes J ha.1]
  rw [count_closed_conjugate J w d a (base J) h,fixes J hd,ha.2,score_conj]

private theorem nielsen_fits (r : Frame) (m : Move) (h : Fits J w r.u ∧ Fits J w r.v) :
    Fits J w (nielsen r m).u ∧ Fits J w (nielsen r m).v := by
  cases m
  · exact ⟨fits_inv J w h.1,h.2⟩
  · exact ⟨h.1,fits_inv J w h.2⟩
  · exact ⟨fits_mul J w h.1 h.2,h.2⟩
  · exact ⟨h.1,fits_mul J w h.2 h.1⟩
  · exact ⟨fits_mul J w h.1 (fits_inv J w h.2),h.2⟩
  · exact ⟨h.1,fits_mul J w h.2 (fits_inv J w h.1)⟩
  · exact ⟨h.2,h.1⟩

theorem history_fits {r s : Frame} (h : History J r s) (hr : Fits J w r.u ∧ Fits J w r.v) :
    Fits J w s.u ∧ Fits J w s.v := by
  induction h with
  | nil => exact hr
  | snoc _ hs ih =>
    cases hs with
    | nl m => exact nielsen_fits J w _ m ih
    | cc _ _ hd => exact ⟨ih.1,fits_conj J w hd ih.2⟩

private def fitSub : Subgroup Verify.F where
  carrier := {a | Fits J w a}
  one_mem' := by
    change Fits J w 1
    refine ⟨by rw [map_one]; exact J.one_mem,?_⟩
    rw [count_one,score,exp_one]
    simp
  mul_mem' := fits_mul J w
  inv_mem' := fits_inv J w

theorem closure_fits (s : Frame) (hs : Fits J w s.u ∧ Fits J w s.v) (a : Verify.F)
    (hw : a ∈ Subgroup.closure {s.u,s.v}) : Fits J w a := by
  have e : Subgroup.closure {s.u,s.v} ≤ fitSub J w := by
    refine (Subgroup.closure_le (fitSub J w)).2 ?_
    intro t ht
    rcases (show t=s.u ∨ t=s.v by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht) with rfl | rfl
    · exact hs.1
    · exact hs.2
  exact e hw

theorem initial_fits (hL : AK3.RestartBands.baseL ≤ J) :
    Fits J w initial.u ∧ Fits J w initial.v := by
  refine ⟨⟨hL initial_images.1,?_⟩,⟨hL initial_images.2,?_⟩⟩
  · change count J w P0 (base J) = score J w P0
    rw [score,p_exp]
    change _ = (0 - (-1)) * count J w P0 (base J) + 0 * count J w Q0 (base J)
    ring
  · change count J w Q0 (base J) = score J w Q0
    rw [score,q_exp]
    change _ = (1 - 1) * count J w P0 (base J) + 1 * count J w Q0 (base J)
    ring

end
open Lean in
run_cmd do
  for d in [``score_pow,``history_fits,``closure_fits,``initial_fits] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartRefined
