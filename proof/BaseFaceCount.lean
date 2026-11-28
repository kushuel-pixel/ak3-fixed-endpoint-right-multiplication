import BaseConnected

namespace AK3.SSeven.FreeCap.BaseZero
open Equiv CapSchedule Scaffold BandOverlay BandDeletion SewnCount Surgery ScaffoldBands
variable {B I : Type} [Finite B] [Finite I]

omit [Finite B] [Finite I] in
theorem original_step (p : Perm B) (q : Perm I) (b : B) :
    (overlay p q).SameCycle (original b) (port b) :=
  ⟨1,by rw [zpow_one,overlay_original]⟩

omit [Finite I] in
theorem outer_same (p : Perm B) (q : Perm I) (h : ∀ a b, p.SameCycle a b)
    (x y : B×Bool) :
    (overlay p q).SameCycle (.inl x) (.inl y) := by
  obtain ⟨a,u⟩ := x
  obtain ⟨b,v⟩ := y
  have left (t : B) (k : Bool) : (overlay p q).SameCycle (.inl (t,k)) (port t) := by
    cases k
    · exact original_step p q t
    · exact Perm.SameCycle.refl _ _
  exact (left a u).trans ((overlay_port_reaches p q (h a b)).trans (left b v).symm)

def augmentedFaceEquiv (p : Perm B) (q : Perm I) (b : B)
    (one : ∀ a b, p.SameCycle a b) : Orbits (overlay p q) ≃ Option (Orbits q) where
  toFun := Quotient.lift (fun x => match x with | .inl _ => none | .inr i => some (Quotient.mk _ i)) (by
    intro x y e
    rcases x with x|x <;> rcases y with y|y
    · rfl
    · exact False.elim (no_mixed_cycle p q x y e)
    · exact False.elim (no_mixed_cycle p q y x e.symm)
    · exact congrArg some (Quotient.sound ((inner_cycles p q x y).mp e)))
  invFun
    | none => Quotient.mk _ (port b)
    | some x => Quotient.lift (fun i => Quotient.mk _ (.inr i))
        (fun i j e => Quotient.sound ((inner_cycles p q i j).mpr e)) x
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      rcases x with x|x
      · exact Quotient.sound (outer_same p q one (b,true) x)
      · rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some x =>
      induction x using Quotient.inductionOn with
      | _ x => rfl

theorem outer_pos (ds : List Cell) : 0<(outer 0 ds).length := by
  have eq := congrArg List.length (outer_letters 0 ds)
  simp [letters] at eq
  omega

theorem base_face_count (ds : List Cell) :
    Nat.card (Orbits (faces (verticesRotation ds) (baseBands ds)))=ds.length+2 := by
  rw [base_faces]
  rw [Nat.card_congr (augmentedFaceEquiv (perimeter ds).formPerm (faceForward ds) (⟨0,outer_pos ds⟩ : Boundary ds) (fun a b =>
    CapSchedule.form_same (List.nodup_finRange _) (by simp) (by simp))),
    Finite.card_option,face_count]

theorem base_edge_count (ds : List Cell) : (baseBands ds).length=(core 0 ds).length := by
  simp [baseBands,scaffoldPairs,ScaffoldBands.onPairs]

theorem base_zero_iff (ds : List Cell) :
    gap (verticesRotation ds) (baseBands ds)=0 ↔
    Nat.card (Orbits (verticesRotation ds)) + ds.length = (core 0 ds).length := by
  unfold gap Switch.deficit
  rw [base_face_count,base_edge_count,base_component_one]
  omega

#print axioms augmentedFaceEquiv
#print axioms base_zero_iff
end AK3.SSeven.FreeCap.BaseZero
