import BandGraph

namespace AK3.SSeven.FreeCap.BandDeletion
open Equiv Switch SewnCount BandOverlay
variable {D : Type}

theorem closure_respects {r : D → D → Prop} {X : Type} {f : D → X}
    (h : ∀ {a b}, r a b → f a=f b) {a b : D} (t : Relation.EqvGen r a b) : f a=f b := by
  induction t with
  | rel a b h' => exact h h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def comp_snoc (rot : Perm D) (tr : List (D×D)) (a b : D) :
    Quotient (comp rot (tr++[(a,b)])) ≃ joinedComponents (comp rot tr) a b where
  toFun := Quotient.lift (fun x => Quot.mk _ x) (by
    intro x y h
    apply closure_respects _ h
    intro x y j
    rcases j with j|j
    · exact Quot.sound (Or.inl (comp_link rot tr (Or.inl j)))
    · rcases List.mem_append.mp j with j|j
      · exact Quot.sound (Or.inl (comp_link rot tr (Or.inr j)))
      · have e := List.mem_singleton.mp j
        exact Quot.sound (Or.inr ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩))
  invFun := Quot.lift (cls rot (tr++[(a,b)])) (by
    intro x y j
    rcases j with j|⟨rfl,rfl⟩
    · apply closure_respects _ j
      intro x y h
      rcases h with h|h
      · exact Quotient.sound (comp_link rot _ (Or.inl h))
      · exact cls_band rot _ (List.mem_append_left _ h)
    · exact cls_band rot _ (List.mem_append_right _ (List.mem_singleton_self _)))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun _ => rfl)

theorem empty_same [DecidableEq D] [Finite D] (rot : Perm D) (x y : D) :
    (comp rot []).r x y ↔ rot.SameCycle x y := by
  constructor
  · intro h
    have t : Relation.EqvGen (link rot []) x y := h
    clear h
    induction t with
    | rel a b e =>
      rcases e with rfl|e
      · exact ⟨1,by simp⟩
      · simp at e
    | refl => exact Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro h
    apply face_within rot []
    simpa [faces,bandPerm] using h

def comp_empty [DecidableEq D] [Finite D] (rot : Perm D) :
    Quotient (comp rot []) ≃ Orbits rot where
  toFun := Quotient.lift (Quotient.mk _) (fun a b e => Quotient.sound ((empty_same rot a b).mp e))
  invFun := Quotient.lift (Quotient.mk _) (fun a b e => Quotient.sound ((empty_same rot a b).mpr e))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quotient.inductionOn x (fun _ => rfl)

#print axioms comp_snoc
#print axioms comp_empty
end AK3.SSeven.FreeCap.BandDeletion
