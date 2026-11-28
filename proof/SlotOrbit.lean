import SlotReturn

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv SewnCount Switch
variable {D : Type} [Finite D] (p : Perm D) (K : D → Prop)

theorem reach_after_prune (n : Nat) (x y : Subtype K) (e : (p^n) x.val=y.val) :
    (prune p K).SameCycle x y := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact (Subtype.ext e).sameCycle _
    · let k := len p K x
      have hspec := len_spec p K x
      have le : k≤n := by
        by_contra! lt
        exact hspec.2.2 n (Nat.pos_of_ne_zero hn) lt (e.symm ▸ y.property)
      have eq : (p^(n-k)) (prune p K x).val = y.val := by
        rw [prune_spec,forward_two]
        have a : n-k+len p K x=n := by change n-k+k=n; omega
        rwa [a]
      have shorter : n-k<n := by have hk : 0<k := hspec.1; omega
      have path := ih (n-k) shorter (prune p K x) eq
      exact (show (prune p K).SameCycle x (prune p K x) from ⟨1,by simp⟩).trans path

theorem project_same (x y : Subtype K) :
    (prune p K).SameCycle x y ↔ p.SameCycle x.val y.val := by
  constructor
  · intro h
    let f : Subtype K → Orbits p := fun d => Quotient.mk _ d.val
    have s (a : Subtype K) : f a=f (prune p K a) := by
      apply Quotient.sound
      exact ⟨len p K a,by rw [zpow_natCast,prune_spec]⟩
    exact Quotient.exact (same_from_step s h)
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    exact reach_after_prune p K n x y e

def Hits (o : Orbits p) : Prop :=
  ∃ x : Subtype K, (Quotient.mk _ x.val : Orbits p)=o

noncomputable def mapOrbit : Orbits (prune p K) → {o : Orbits p // Hits p K o} :=
  Quotient.lift (fun x => ⟨Quotient.mk _ x.val,⟨x,rfl⟩⟩)
    (fun x y h => Subtype.ext (Quotient.sound ((project_same p K x y).mp h)))

theorem mapOrbit_inj : Function.Injective (mapOrbit p K) := by
  intro x y e
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      apply Quotient.sound
      apply (project_same p K x y).mpr
      have q := congrArg (fun z : {o : Orbits p // Hits p K o} => z.val) e
      exact Quotient.exact q

theorem mapOrbit_surj : Function.Surjective (mapOrbit p K) := by
  intro o
  obtain ⟨x,e⟩ := o.property
  exact ⟨Quotient.mk _ x,Subtype.ext e⟩

/-- Pruning preserves exactly the orbits that meet the retained slots,
without a size bound on an interval of removed slots. -/
noncomputable def retainedOrbitEquiv :
    Orbits (prune p K) ≃ {o : Orbits p // Hits p K o} :=
  Equiv.ofBijective (mapOrbit p K) ⟨mapOrbit_inj p K,mapOrbit_surj p K⟩

#print axioms project_same
#print axioms retainedOrbitEquiv
end AK3.SSeven.FreeCap.SlotPrune
