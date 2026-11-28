import SlotOrbit

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv SewnCount
variable {D : Type} [Finite D] (p A : Perm D) (K : D → Prop)

omit [Finite D] in
theorem first_length_unique {r : Perm D} {x : D} {m n : Nat}
    (u : First r K x m) (v : First r K x n) : m=n := by
  rcases lt_trichotomy m n with q|q|q
  · exact False.elim (v.2.2 _ u.1 q u.2.1)
  · exact q
  · exact False.elim (u.2.2 _ v.1 q v.2.1)

theorem track (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
    (fixed : ∀ x, ¬K x → A x=x)
    (x : Subtype K) (n : Nat) (pos : 0<n) (last : n≤len p K (ak x)) :
    ((p*A)^n) x.val=(p^n) (ak x).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      rw [pow_one,pow_one,Perm.mul_apply,lifted]
    · have np : 0<n := Nat.pos_of_ne_zero e
      have nlt : n<len p K (ak x) := by omega
      rw [pow_succ' (p*A),pow_succ' p,Perm.mul_apply,Perm.mul_apply,ih np (by omega)]
      change p (A ((p^n) (ak x).val)) = _
      rw [fixed _ ((len_spec p K (ak x)).2.2 n np nlt)]
      rfl

/-- Removing unpaired slots commutes with forming the face successor:
take the retained mate first, then the first surviving vertex step. -/
theorem prune_face (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
    (fixed : ∀ x, ¬K x → A x=x) :
    prune (p*A) K = prune p K * ak := by
  apply Equiv.ext
  intro x
  let n := len p K (ak x)
  have h := len_spec p K (ak x)
  have ff : First (p*A) K x.val n := by
    refine ⟨h.1,?_,?_⟩
    · rw [track p A K ak lifted fixed x n h.1 (by omega)]
      exact h.2.1
    · intro j hj jl
      rw [track p A K ak lifted fixed x j hj (by omega)]
      exact h.2.2 j hj jl
  have e := first_length_unique K (len_spec (p*A) K x) ff
  apply Subtype.ext
  rw [Perm.mul_apply,prune_spec,prune_spec,e]
  exact track p A K ak lifted fixed x n h.1 (by omega)

#print axioms track
#print axioms prune_face
end AK3.SSeven.FreeCap.SlotPrune
