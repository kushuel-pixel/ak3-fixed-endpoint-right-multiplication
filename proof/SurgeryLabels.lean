import SurgeryReturn

namespace AK3.SSeven.FreeCap.Surgery.Wiring

variable {D : Type} (W : Wiring D)

theorem read_path {x : D} (hk : W.keep x) (n : Nat)
    (pos : 0<n) (avoid : ∀ j, 0<j → j<n → ¬W.keep ((W.turn^j) x)) :
    W.read ((W.turn^n) x)=((W.read x).1, !(W.read x).2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      rw [pow_one]
      exact W.turn_read_keep hk
    · have p : 0<n := by omega
      rw [pow_succ',Equiv.Perm.mul_apply,W.turn_read_other (avoid n p (by omega))]
      exact ih p (fun j hj jn => avoid j hj (by omega))

theorem sewn_read [Finite D] (x : W.Retained) :
    W.read ((W.sewnOpposite x).val)=((W.read x.val).1, !(W.read x.val).2) :=
  W.read_path x.property (W.time x) (W.time_spec x).1 (W.time_spec x).2.2

theorem sewn_no_fixed [Finite D] (x : W.Retained) : W.sewnOpposite x ≠ x := by
  intro eq
  have h := W.sewn_read x
  rw [eq] at h
  have e := congrArg Prod.snd h
  cases h' : (W.read x.val).2 <;> simp [h'] at e

#print axioms sewn_read
#print axioms sewn_no_fixed
end AK3.SSeven.FreeCap.Surgery.Wiring
