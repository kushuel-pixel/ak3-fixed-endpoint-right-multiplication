import OrbitBalance

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv SewnCount Switch BandDeletion
variable {D : Type} [Finite D] (p A : Perm D) (K : D → Prop)

def mix (p A : Perm D) (x y : D) : Prop := p.SameCycle x y ∨ A x=y
abbrev Mix (p A : Perm D) := Quot (mix p A)
abbrev mrep (p A : Perm D) (x : D) : Mix p A := Quot.mk _ x

variable (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
variable (fixed : ∀ x, ¬K x → A x=x)

noncomputable def pushVertex (o : Orbits p) : Mix (prune p K) ak ⊕ Lost p K := by
  classical
  exact if h : Hits p K o then .inl (mrep _ _ (Classical.choose h)) else .inr ⟨o,h⟩

theorem pushVertex_kept (x : Subtype K) :
    pushVertex p K ak (rep p x.val) = .inl (mrep (prune p K) ak x) := by
  classical
  have h : Hits p K (rep p x.val) := ⟨x,rfl⟩
  unfold pushVertex
  rw [dite_eq_left h]
  apply congrArg Sum.inl
  exact Quot.sound (.inl ((project_same p K _ _).mpr (Quotient.exact (Classical.choose_spec h))))

noncomputable def pushMix : Mix p A → Mix (prune p K) ak ⊕ Lost p K :=
  Quot.lift (fun x => pushVertex p K ak (rep p x)) (by
    intro x y h
    rcases h with h|rfl
    · exact congrArg (pushVertex p K ak) (Quotient.sound h)
    · by_cases hx : K x
      · let xx : Subtype K := ⟨x,hx⟩
        change pushVertex p K ak (rep p xx.val) = pushVertex p K ak (rep p (A xx.val))
        rw [←lifted xx,pushVertex_kept,pushVertex_kept]
        exact congrArg Sum.inl (Quot.sound (.inr rfl))
      · rw [fixed x hx])

def pullKept : Mix (prune p K) ak → Mix p A :=
  Quot.lift (fun x => mrep p A x.val) (by
    intro x y h
    rcases h with h|rfl
    · exact Quot.sound (.inl ((project_same p K x y).mp h))
    · exact Quot.sound (.inr (lifted x).symm))

def pullVertex : Orbits p → Mix p A :=
  Quotient.lift (mrep p A) (fun _ _ h => Quot.sound (.inl h))

noncomputable def mixEquiv : Mix p A ≃ Mix (prune p K) ak ⊕ Lost p K where
  toFun := pushMix p A K ak lifted fixed
  invFun
    | .inl m => pullKept p A K ak lifted m
    | .inr o => pullVertex p A o.val
  left_inv m := by
    induction m using Quot.ind with
    | _ x =>
      change (match pushVertex p K ak (rep p x) with
        | .inl m => pullKept p A K ak lifted m
        | .inr o => pullVertex p A o.val) = mrep p A x
      classical
      unfold pushVertex
      by_cases h : Hits p K (rep p x)
      · rw [dite_eq_left h]
        exact congrArg (pullVertex p A) (Classical.choose_spec h)
      · rw [dite_eq_right h]
        rfl
  right_inv m := by
    rcases m with m|⟨o,h⟩
    · induction m using Quot.ind with
      | _ x => exact pushVertex_kept p K ak x
    · induction o using Quotient.inductionOn with
      | _ x =>
        change pushVertex p K ak (rep p x) = _
        simp [pushVertex,h]

include lifted fixed in
theorem comp_card_split :
    Nat.card (Mix p A) = Nat.card (Mix (prune p K) ak)+Nat.card (Lost p K) := by
  rw [Nat.card_congr (mixEquiv p A K ak lifted fixed),Nat.card_sum]

#print axioms mixEquiv
#print axioms comp_card_split
end AK3.SSeven.FreeCap.SlotPrune
