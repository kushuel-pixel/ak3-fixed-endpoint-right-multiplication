import SlotFaces

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv SewnCount
variable {D : Type} (p A : Perm D) (K : D → Prop)

def Miss (x : D) : Prop := ∀ n : Nat, ¬ K ((p^n) x)

theorem off_graph {x : D} (fixed : ∀ x, ¬K x → A x=x)
    (avoid : Miss p K x) (n : Nat) :
    ((p*A)^n) x=(p^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (p*A),pow_succ' p,Perm.mul_apply,Perm.mul_apply,ih]
    change p (A ((p^n) x))=p ((p^n) x)
    rw [fixed _ (avoid n)]

theorem off_graph_rev {x : D} (fixed : ∀ x, ¬K x → A x=x)
    (avoid : Miss (p*A) K x) (n : Nat) :
    ((p*A)^n) x=(p^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (p*A),pow_succ' p,Perm.mul_apply,Perm.mul_apply]
    change p (A (((p*A)^n) x))=p ((p^n) x)
    rw [fixed _ (avoid n),ih]

theorem misses_same {x : D} (fixed : ∀ x, ¬K x → A x=x) :
    Miss p K x ↔ Miss (p*A) K x := by
  constructor
  · intro h n
    rw [off_graph p A K fixed h n]
    exact h n
  · intro h n
    rw [←off_graph_rev p A K fixed h n]
    exact h n

/-- A discarded orbit that does not meet any retained slot is the same
as a vertex or a face orbit. There is no change of its underlying slots. -/
theorem missing_cycle_same [Finite D] {x y : D} (fixed : ∀ x, ¬K x → A x=x)
    (away : Miss p K x) : p.SameCycle x y ↔ (p*A).SameCycle x y := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    exact ⟨n,by rw [zpow_natCast,off_graph p A K fixed away n,e]⟩
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    exact ⟨n,by rw [zpow_natCast,←off_graph p A K fixed away n,e]⟩

#print axioms misses_same
#print axioms missing_cycle_same
end AK3.SSeven.FreeCap.SlotPrune
