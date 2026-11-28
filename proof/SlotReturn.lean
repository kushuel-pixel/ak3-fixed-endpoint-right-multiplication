import CloseBase

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv
variable {D : Type} (p : Perm D) (K : D → Prop)

def First (x : D) (n : Nat) : Prop :=
  0<n ∧ K ((p^n) x) ∧ ∀ j, 0<j → j<n → ¬ K ((p^j) x)

theorem first_exists [Finite D] (x : Subtype K) : ∃ n, First p K x.val n := by
  classical
  let P : Nat → Prop := fun n => 0<n ∧ K ((p^n) x.val)
  have ex : ∃ n, P n := by
    refine ⟨orderOf p,orderOf_pos p,?_⟩
    rw [pow_orderOf_eq_one]
    exact x.property
  obtain ⟨pos,ret⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,pos,ret,fun j hj jn k =>
    (Nat.not_le_of_lt jn) (Nat.find_min' ex ⟨hj,k⟩)⟩

noncomputable def len [Finite D] (x : Subtype K) : Nat :=
  Classical.choose (first_exists p K x)

theorem len_spec [Finite D] (x : Subtype K) : First p K x.val (len p K x) :=
  Classical.choose_spec (first_exists p K x)

noncomputable def next [Finite D] (x : Subtype K) : Subtype K :=
  ⟨(p^(len p K x)) x.val,(len_spec p K x).2.1⟩

theorem forward_two (a b : Nat) (x : D) : (p^a) ((p^b) x) = (p^(a+b)) x := by
  rw [pow_add,Perm.mul_apply]

theorem first_inj [Finite D] : Function.Injective (next p K) := by
  intro a b eq
  have H := congrArg (fun t : Subtype K => t.val) eq
  let m := len p K a
  let n := len p K b
  change (p^m) a.val=(p^n) b.val at H
  have hA := len_spec p K a
  have hB := len_spec p K b
  have cmp {a b : D} {m n : Nat} (H : (p^m) a=(p^n) b)
      (ha : K a) (hp : 0<m) (F : First p K b n) : n≤m := by
    by_contra! lt
    have h : m+(n-m)=n := by omega
    have e : a=(p^(n-m)) b := (p^m).injective (by rw [forward_two,h]; exact H)
    exact F.2.2 (n-m) (by omega) (by omega) (e ▸ ha)
  have same : m=n := Nat.le_antisymm
    (cmp H.symm b.property hB.1 hA) (cmp H a.property hA.1 hB)
  rw [same] at H
  exact Subtype.ext ((p^n).injective H)

noncomputable def prune [Finite D] : Perm (Subtype K) :=
  Equiv.ofBijective (next p K) ⟨first_inj p K,Finite.surjective_of_injective (first_inj p K)⟩

theorem prune_spec [Finite D] (x : Subtype K) :
    (prune p K x).val=(p^(len p K x)) x.val := rfl

#print axioms first_inj
#print axioms prune
end AK3.SSeven.FreeCap.SlotPrune
