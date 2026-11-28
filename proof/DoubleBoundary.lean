import ExactSchedule

namespace AK3.SSeven.FreeCap.BandOverlay
open Equiv Switch SewnCount

variable {B I : Type}

def twice (p : Perm B) : Perm (B×Bool) where
  toFun := fun (a,b) => if b then (p a,false) else (a,true)
  invFun := fun (a,b) => if b then (a,false) else (p.symm a,true)
  left_inv := by rintro ⟨a,b⟩; cases b <;> simp
  right_inv := by rintro ⟨a,b⟩; cases b <;> simp

def overlay (p : Perm B) (q : Perm I) : Perm ((B×Bool)⊕I) :=
  Equiv.sumCongr (twice p) q

def port (a : B) : (B×Bool)⊕I := .inl (a,true)
def original (a : B) : (B×Bool)⊕I := .inl (a,false)

@[simp] theorem overlay_port (p : Perm B) (q : Perm I) (a : B) :
    overlay p q (port a)=original (p a) := rfl

@[simp] theorem overlay_original (p : Perm B) (q : Perm I) (a : B) :
    overlay p q (original a)=port a := rfl

@[simp] theorem overlay_inner (p : Perm B) (q : Perm I) (i : I) :
    overlay p q (.inr i)=.inr (q i) := rfl

theorem overlay_port_pow (p : Perm B) (q : Perm I) (n : Nat) (a : B) :
    (overlay p q ^ (2*n)) (port a)=port ((p^n) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2*(n+1)=1+(1+2*n) := by omega
    rw [e,pow_add,pow_add,Perm.mul_apply,Perm.mul_apply,ih,pow_one,overlay_port,overlay_original,
      pow_succ',Perm.mul_apply]

theorem overlay_port_reaches [Finite B] (p : Perm B) (q : Perm I)
    {a b : B} (h : p.SameCycle a b) :
    (overlay p q).SameCycle (port a) (port b) := by
  obtain ⟨n,_,e⟩ := Perm.SameCycle.exists_pow_eq' h
  exact ⟨(2*n : Nat),by rw [zpow_natCast,overlay_port_pow,e]⟩

theorem overlay_inner_pow (p : Perm B) (q : Perm I) (n : Nat) (i : I) :
    (overlay p q ^ n) (.inr i)=.inr ((q^n) i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih,overlay_inner]

theorem inner_cycles [Finite B] [Finite I] (p : Perm B) (q : Perm I) (i j : I) :
    (overlay p q).SameCycle (.inr i) (.inr j) ↔ q.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    rw [overlay_inner_pow] at e
    exact ⟨n,by rw [zpow_natCast]; exact Sum.inr.inj e⟩
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    exact ⟨n,by rw [zpow_natCast,overlay_inner_pow,e]⟩

theorem no_mixed_cycle [Finite B] [Finite I] (p : Perm B) (q : Perm I) (x : B×Bool) (i : I) :
    ¬ (overlay p q).SameCycle (.inl x) (.inr i) := by
  intro h
  obtain ⟨n,_,e⟩ := h.symm.exists_pow_eq'
  rw [overlay_inner_pow] at e
  cases e

theorem overlay_switch [DecidableEq B] [DecidableEq I] (p : Perm B) (q : Perm I) (a b : B) :
    twist (overlay p q) (port a) (port b) = overlay (twist p a b) q := by
  ext v
  change overlay p q (Equiv.swap (port a) (port b) v) = _
  rcases v with (⟨d,k⟩|i)
  · cases k
    · have e : original d ≠ (port a : (B×Bool)⊕I) := by simp [original,port]
      have f : original d ≠ (port b : (B×Bool)⊕I) := by simp [original,port]
      change overlay p q (Equiv.swap (port a) (port b) (original d)) = _
      rw [Equiv.swap_apply_of_ne_of_ne e f]
      rfl
    · change overlay p q (Equiv.swap (port a) (port b) (port d)) = _
      have e : Equiv.swap (port a) (port b) (port d : (B×Bool)⊕I) =
          port (Equiv.swap a b d) := by
        simp only [Equiv.swap_apply_def,port,Sum.inl.injEq,Prod.mk.injEq,and_true]
        split_ifs <;> rfl
      rw [e]
      rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [port]) (by simp [port])]
    rfl

#print axioms overlay_port_reaches
#print axioms inner_cycles
#print axioms overlay_switch
end AK3.SSeven.FreeCap.BandOverlay
