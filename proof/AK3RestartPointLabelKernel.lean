import AK3RestartPointLabels
import AK3RestartFamilyHistory

namespace AK3.RestartPointLabels
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartHistory
noncomputable section
variable {A : Type} [Group A] (J : Subgroup fQuot) (w : Cos J → A)

theorem label_pow_fixed (z : Verify.F) (c : Cos J)
    (hc : rightMove J (fPi z) c = c) (m : ℕ) :
    readLabel J w (z^m) c = (readLabel J w z c)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,label_one]
  | succ m ih => rw [pow_succ',label_mul,hc,ih,pow_succ']

theorem label_zpow_fixed (z : Verify.F) (c : Cos J)
    (hc : rightMove J (fPi z) c = c) (m : ℤ) :
    readLabel J w (z^m) c = (readLabel J w z c)^m := by
  cases m with
  | ofNat m =>
    change readLabel J w (z^(m:ℤ)) c = (readLabel J w z c)^(m:ℤ)
    rw [zpow_natCast,zpow_natCast,label_pow_fixed J w z c hc]
  | negSucc m =>
    rw [show (Int.negSucc m : ℤ) = -((m+1:ℕ):ℤ) by omega,zpow_neg,zpow_neg,
      zpow_natCast,zpow_natCast,label_inv,map_pow]
    have e : rightMove J ((fPi z)^ (m+1)) c = c := by
      induction m with
      | zero => simpa only [Nat.zero_add,pow_one] using hc
      | succ m ih => rw [pow_succ,rightMove_mul,ih,hc]
    have ei := congrArg (rightMove J (((fPi z)^(m+1))⁻¹)) e
    rw [← rightMove_mul,mul_inv_cancel,rightMove_one] at ei
    rw [← ei,label_pow_fixed J w z c hc]

def Quiet (z : Verify.F) : Prop :=
  fPi z ∈ J ∧ readLabel J w z (coset J 1) = 1

private theorem fixes {z : Verify.F} (hz : fPi z ∈ J) :
    rightMove J (fPi z) (coset J 1) = coset J 1 := (rightPerm_base_iff J _).2 hz

theorem quiet_mul {a b : Verify.F} (ha : Quiet J w a) (hb : Quiet J w b) :
    Quiet J w (a*b) := by
  refine ⟨by rw [map_mul]; exact J.mul_mem ha.1 hb.1,?_⟩
  rw [label_mul,fixes J ha.1,ha.2,hb.2,one_mul]

theorem quiet_inv {a : Verify.F} (ha : Quiet J w a) : Quiet J w a⁻¹ := by
  have h : fPi a⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem ha.1
  have e := fixes J h
  rw [map_inv] at e
  exact ⟨h,by rw [label_inv,e,ha.2,inv_one]⟩

theorem quiet_conj {d a : Verify.F} (hd : fPi d ∈ J) (ha : Quiet J w a) :
    Quiet J w (d*a*d⁻¹) := by
  refine ⟨by rw [map_mul,map_mul,map_inv]; exact J.mul_mem (J.mul_mem hd ha.1) (J.inv_mem hd),?_⟩
  have h : rightMove J (fPi a) (rightMove J (fPi d) (coset J 1)) = rightMove J (fPi d) (coset J 1) := by
    rw [fixes J hd,fixes J ha.1]
  rw [label_closed_conjugate J w d a (coset J 1) h,fixes J hd,ha.2,mul_one,mul_inv_cancel]

private theorem nielsen_quiet (r : Frame) (m : Move) (h : Quiet J w r.u ∧ Quiet J w r.v) :
    Quiet J w (nielsen r m).u ∧ Quiet J w (nielsen r m).v := by
  cases m
  · exact ⟨quiet_inv J w h.1,h.2⟩
  · exact ⟨h.1,quiet_inv J w h.2⟩
  · exact ⟨quiet_mul J w h.1 h.2,h.2⟩
  · exact ⟨h.1,quiet_mul J w h.2 h.1⟩
  · exact ⟨quiet_mul J w h.1 (quiet_inv J w h.2),h.2⟩
  · exact ⟨h.1,quiet_mul J w h.2 (quiet_inv J w h.1)⟩
  · exact ⟨h.2,h.1⟩

theorem history_quiet {r s : Frame} (h : History J r s)
    (hr : Quiet J w r.u ∧ Quiet J w r.v) : Quiet J w s.u ∧ Quiet J w s.v := by
  induction h with
  | nil => exact hr
  | snoc _ hs ih =>
    cases hs with
    | nl m => exact nielsen_quiet J w _ m ih
    | cc _ _ hd => exact ⟨ih.1,quiet_conj J w hd ih.2⟩

private def quietSub : Subgroup Verify.F where
  carrier := {z | Quiet J w z}
  one_mem' := ⟨by rw [map_one]; exact J.one_mem,label_one J w _⟩
  mul_mem' := quiet_mul J w
  inv_mem' := quiet_inv J w

theorem closure_quiet (s : Frame) (hs : Quiet J w s.u ∧ Quiet J w s.v) (z : Verify.F)
    (hz : z ∈ Subgroup.closure {s.u,s.v}) : Quiet J w z := by
  have h : Subgroup.closure {s.u,s.v} ≤ quietSub J w := by
    refine (Subgroup.closure_le (quietSub J w)).2 ?_
    intro t ht
    rcases (show t=s.u ∨ t=s.v by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht) with rfl | rfl
    · exact hs.1
    · exact hs.2
  exact h hz

theorem history_blocks_nontrivial {r s : Frame} (h : History J r s)
    (hr : Quiet J w r.u ∧ Quiet J w r.v) (g z : Verify.F) (m : ℤ)
    (closed : rightMove J (fPi z) (rightMove J (fPi g) (coset J 1)) =
      rightMove J (fPi g) (coset J 1))
    (hn : (readLabel J w z (rightMove J (fPi g) (coset J 1)))^m ≠ 1) :
    g*z^m*g⁻¹ ∉ Subgroup.closure {s.u,s.v} := by
  intro mem
  have q := closure_quiet J w s (history_quiet J w h hr) _ mem
  let c := rightMove J (fPi g) (coset J 1)
  have hc : ∀ n : ℕ, rightMove J ((fPi z)^n) c = c := by
    intro n
    induction n with
    | zero => rw [pow_zero,rightMove_one]
    | succ n ih => rw [pow_succ,rightMove_mul,ih,closed]
  have hm : rightMove J (fPi (z^m)) c = c := by
    rw [map_zpow]
    cases m with
    | ofNat n =>
      change rightMove J ((fPi z)^(n:ℤ)) c = c
      rw [zpow_natCast,hc]
    | negSucc n =>
      rw [show (Int.negSucc n : ℤ) = -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
      have ei := congrArg (rightMove J (((fPi z)^(n+1))⁻¹)) (hc (n+1))
      rw [← rightMove_mul,mul_inv_cancel,rightMove_one] at ei
      exact ei.symm
  have e := q.2
  rw [label_closed_conjugate J w g (z^m) (coset J 1) hm,label_zpow_fixed J w z c closed] at e
  apply hn
  calc
    _ = (readLabel J w g (coset J 1))⁻¹ *
      (readLabel J w g (coset J 1) * (readLabel J w z c)^m * (readLabel J w g (coset J 1))⁻¹) *
      readLabel J w g (coset J 1) := by dsimp only [c]; group
    _ = 1 := by rw [e,mul_one,inv_mul_cancel]

end
open Lean in
run_cmd do
  for d in [``label_pow_fixed,``label_zpow_fixed,``history_quiet,``closure_quiet,``history_blocks_nontrivial] do
    let as ← Lean.collectAxioms d
    unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {as}"
end AK3.RestartPointLabels
