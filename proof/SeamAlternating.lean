import SeamStep

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandOverlay CapSchedule

theorem original_pow {B I : Type} (p : Perm B) (q : Perm I) (n : Nat) (a : B) :
    (overlay p q ^ (2*n)) (original a)=original ((p^n) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2*(n+1)=1+(1+2*n) := by omega
    rw [e,pow_add,pow_add,Perm.mul_apply,Perm.mul_apply,ih,pow_one,overlay_original,
      overlay_port,pow_succ',Perm.mul_apply]

/-- A literal interval on the perimeter lifts to the signed original
dart slots of the dual. The extra ports of the augmented construction
are never paired during smoothing. -/
theorem lift_cancel_interval {B I : Type} [DecidableEq B]
    {base : List B} (nd : base.Nodup) (q : Perm I)
    (pre tail : List B) (a b : B) (s : (pre++a::b::tail).Sublist base)
    (bands : List (New B I × New B I))
    (live : ∀ i, original i ∈ used bands ↔ i∈pre++a::b::tail)
    (quiet : ∀ i, port i ∉ used bands) :
    ∃ n : Nat, 0<n ∧ (overlay base.formPerm q ^ n) (original a)=original b ∧
      ∀ j, 0<j → j<n → (overlay base.formPerm q ^ j) (original a) ∉ used bands := by
  obtain ⟨n,pos,e,g⟩ := sublist_adjacent_interval nd pre tail a b s
  refine ⟨2*n,by omega,by rw [original_pow,e],?_⟩
  intro j hj hlt
  rcases Nat.mod_two_eq_zero_or_one j with even|odd
  · have r : j=2*(j/2) := by omega
    rw [r,original_pow,live]
    exact g _ (by omega) (by omega)
  · have r : j=2*(j/2)+1 := by omega
    have v : (overlay base.formPerm q ^ j) (original a) = port ((base.formPerm^(j/2)) a) := by
      conv_lhs => rw [r]
      rw [pow_succ',Perm.mul_apply,original_pow,overlay_original]
    rw [v]
    exact quiet _

#print axioms lift_cancel_interval
end AK3.SSeven.FreeCap.Seam
