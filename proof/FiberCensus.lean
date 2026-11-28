import EulerTransfer

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv
variable {X C : Type}

abbrev Fiber (f : X → C) (k : C) := {x : X // f x=k}

def censusEquiv (f : X → C) : X ≃ Σ k : C, Fiber f k where
  toFun x := ⟨f x,⟨x,rfl⟩⟩
  invFun u := u.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,x,h⟩
    subst k
    rfl

theorem census (f : X → C) [Finite X] [Fintype C] :
    Nat.card X = ∑ k : C, Nat.card (Fiber f k) :=
  (Nat.card_congr (censusEquiv f)).trans Nat.card_sigma

theorem nonnegative_zero {C : Type} [Fintype C] (δ : C → Int)
    (nn : ∀ k, 0≤δ k) (sumZero : (∑ k, δ k)=0) :
    ∀ k, δ k=0 := by
  classical
  intro k
  have le : δ k ≤ ∑ j, δ j :=
    Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ k)
  have lo := nn k
  omega

#print axioms census
#print axioms nonnegative_zero
end AK3.SSeven.FreeCap.ComponentCensus
