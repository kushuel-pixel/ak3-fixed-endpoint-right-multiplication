import ScaffoldAudit

namespace AK3.SSeven.FreeCap.Surgery

open Equiv

structure Wiring (D : Type) where
  original : Equiv.Perm D
  cap : Equiv.Perm D
  keep : D → Prop
  orig_inv : ∀ d, original (original d)=d
  cap_inv : ∀ d, cap (cap d)=d
  cap_fixed : ∀ d, keep d ↔ cap d=d
  read : D → Letter
  orig_read : ∀ d, read (original d)=((read d).1, !(read d).2)
  cap_read : ∀ d, ¬keep d → read (cap d)=((read d).1, !(read d).2)

namespace Wiring

variable {D : Type} (W : Wiring D)

def turn : Equiv.Perm D := W.original * W.cap

theorem turn_read_keep {x : D} (h : W.keep x) :
    W.read (W.turn x) = ((W.read x).1, !(W.read x).2) := by
  change W.read (W.original (W.cap x))=_
  rw [(W.cap_fixed x).mp h,W.orig_read]

theorem turn_read_other {x : D} (h : ¬W.keep x) :
    W.read (W.turn x) = W.read x := by
  change W.read (W.original (W.cap x))=_
  rw [W.orig_read,W.cap_read x h]
  simp

theorem reflect_step (x : D) : W.turn (W.cap (W.turn x)) = W.cap x := by
  change W.original (W.cap (W.cap (W.original (W.cap x)))) = _
  rw [W.cap_inv,W.orig_inv]

theorem reflect_pow (n : Nat) (x : D) :
    (W.turn^n) (W.cap ((W.turn^n) x)) = W.cap x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have a : (W.turn^(n+1)) x = (W.turn^n) (W.turn x) := by
      rw [pow_succ,Equiv.Perm.mul_apply]
    calc
      _ = W.turn ((W.turn^n) (W.cap ((W.turn^(n+1)) x))) :=
        congrArg (fun p : Equiv.Perm D => p (W.cap ((W.turn^(n+1)) x))) (pow_succ' W.turn n)
      _ = _ := by rw [a,ih,reflect_step]

def ReturnSpec (x : D) (n : Nat) : Prop :=
  0<n ∧ W.keep ((W.turn^n) x) ∧
    ∀ j, 0<j → j<n → ¬W.keep ((W.turn^j) x)

theorem reverse_return {x : D} {n : Nat} (h : W.keep x) (r : W.ReturnSpec x n) :
    W.ReturnSpec ((W.turn^n) x) n ∧
      (W.turn^n) ((W.turn^n) x)=x := by
  let y := (W.turn^n) x
  have bX := (W.cap_fixed x).mp h
  have bY : W.cap y=y := (W.cap_fixed y).mp r.2.1
  have e : (W.turn^n) y=x := by
    have e := W.reflect_pow n x
    change (W.turn^n) (W.cap y)=W.cap x at e
    rwa [bX,bY] at e
  refine ⟨⟨r.1,e.symm ▸ h,?_⟩,e⟩
  intro j hj jn jkeep
  let z := (W.turn^(n-j)) x
  have p : (W.turn^j) z=y := by
    dsimp [z,y]
    rw [← Equiv.Perm.mul_apply,← pow_add]
    congr 2
    omega
  have q : (W.turn^j) y=z := by
    have ref := W.reflect_pow j z
    rw [p,bY] at ref
    have fixed := (W.cap_fixed ((W.turn^j) y)).mp jkeep
    rw [ref] at fixed
    exact ref.trans (fixed.symm.trans (W.cap_inv z))
  apply r.2.2 (n-j) (by omega) (by omega)
  change W.keep z
  rwa [←q]

theorem first_return [Finite D] {x : D} (h : W.keep x) :
    ∃ n, W.ReturnSpec x n := by
  classical
  let P : Nat → Prop := fun n => 0<n ∧ W.keep ((W.turn^n) x)
  have ex : ∃ n, P n := by
    refine ⟨orderOf W.turn,orderOf_pos W.turn,?_⟩
    rw [pow_orderOf_eq_one]
    exact h
  have t := Nat.find_spec ex
  exact ⟨Nat.find ex,t.1,t.2,fun j hj hlt hh =>
    (Nat.not_le_of_lt hlt) (Nat.find_min' ex ⟨hj,hh⟩)⟩

theorem return_unique {x : D} {n m : Nat} (a : W.ReturnSpec x n) (b : W.ReturnSpec x m) :
    n=m := by
  rcases lt_trichotomy n m with h|h|h
  · exact False.elim (b.2.2 n a.1 h a.2.1)
  · exact h
  · exact False.elim (a.2.2 m b.1 h b.2.1)

abbrev Retained := {d : D // W.keep d}

noncomputable def time [Finite D] (x : W.Retained) : Nat :=
  Classical.choose (W.first_return x.property)

theorem time_spec [Finite D] (x : W.Retained) : W.ReturnSpec x.val (W.time x) :=
  Classical.choose_spec (W.first_return x.property)

noncomputable def next [Finite D] (x : W.Retained) : W.Retained :=
  ⟨(W.turn^(W.time x)) x.val,(W.time_spec x).2.1⟩

theorem next_next [Finite D] (x : W.Retained) : W.next (W.next x)=x := by
  have h := W.reverse_return x.property (W.time_spec x)
  have he := W.return_unique (W.time_spec (W.next x)) h.1
  apply Subtype.ext
  change (W.turn^(W.time (W.next x))) ((W.turn^(W.time x)) x.val)=x.val
  rw [he]
  exact h.2

noncomputable def sewnOpposite [Finite D] : Equiv.Perm W.Retained where
  toFun := W.next
  invFun := W.next
  left_inv := W.next_next
  right_inv := W.next_next

#print axioms reverse_return
#print axioms sewnOpposite
end Wiring
end AK3.SSeven.FreeCap.Surgery
