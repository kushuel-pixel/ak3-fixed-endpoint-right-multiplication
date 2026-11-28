import SwitchCount

namespace AK3.SSeven.FreeCap.Switch

section
variable {D : Type} (S : Setoid D) (a b : D)

def Extra (x y : D) : Prop := S.r x y ∨ Collapse a b x y

abbrev joinedComponents := Quot (Extra S a b)

abbrev oldComponent (d : D) : Quotient S := Quotient.mk _ d

def extraEquiv : joinedComponents S a b ≃
    Quot (Collapse (oldComponent S a) (oldComponent S b)) where
  toFun := Quot.lift (fun d => Quot.mk _ (oldComponent S d)) (by
    intro x y h
    rcases h with h|⟨rfl,rfl⟩
    · exact congrArg (Quot.mk _) (Quotient.sound h)
    · exact Quot.sound ⟨rfl,rfl⟩)
  invFun := Quot.lift (Quotient.lift (Quot.mk _) (fun _ _ h => Quot.sound (Or.inl h))) (by
    rintro _ _ ⟨rfl,rfl⟩
    exact Quot.sound (Or.inr ⟨rfl,rfl⟩))
  left_inv x := Quot.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun y => Quotient.inductionOn y (fun _ => rfl))

theorem component_merge [Finite D] (h : ¬ S.r a b) :
    Nat.card (joinedComponents S a b) + 1 = Nat.card (Quotient S) := by
  rw [Nat.card_congr (extraEquiv S a b)]
  exact card_point_collapse (fun e => h (Quotient.exact e))

theorem component_same (h : S.r a b) :
    Nat.card (joinedComponents S a b) = Nat.card (Quotient S) := by
  let e : joinedComponents S a b ≃ Quotient S :=
    { toFun := Quot.lift (oldComponent S) (by
        intro x y j
        rcases j with j|⟨rfl,rfl⟩
        · exact Quotient.sound j
        · exact Quotient.sound h)
      invFun := Quotient.lift (Quot.mk _) (fun _ _ j => Quot.sound (Or.inl j))
      left_inv := fun x => Quot.inductionOn x (fun _ => rfl)
      right_inv := fun x => Quotient.inductionOn x (fun _ => rfl) }
  exact Nat.card_congr e

end

#print axioms component_merge
#print axioms component_same
end AK3.SSeven.FreeCap.Switch
