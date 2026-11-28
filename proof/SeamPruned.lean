import SeamSchedule
import EulerTransfer

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands SlotPrune Switch

def isInner {ds : List Cell} : Augmented ds → Prop
  | .inl _ => False
  | .inr _ => True

theorem final_fixed {ds : List Cell} {es : BandList ds} (s : Stage ds [] es)
    (x : Augmented ds) (notInner : ¬ isInner x) : bandPerm es x=x := by
  apply unused_band
  rcases x with ⟨u,k⟩|x
  · cases k
    · exact fun e => List.not_mem_nil ((s.original_live u).mp e)
    · exact s.extra_free u
  · exact False.elim (notInner trivial)

theorem final_mate_keeps {ds : List Cell} {es : BandList ds} (s : Stage ds [] es)
    (x : Subtype (@isInner ds)) : isInner (bandPerm es x.val) := by
  classical
  by_contra h
  have q := final_fixed s _ h
  have e := (bandPerm es).injective q
  exact h (by rw [e]; exact x.property)

noncomputable def finalMate {ds : List Cell} {es : BandList ds} (s : Stage ds [] es) :
    Perm (Subtype (@isInner ds)) where
  toFun x := ⟨bandPerm es x.val,final_mate_keeps s x⟩
  invFun x := ⟨bandPerm es x.val,final_mate_keeps s x⟩
  left_inv x := Subtype.ext (congrArg (fun p : Perm (Augmented ds) => p x.val) (matching_square s.matching))
  right_inv x := Subtype.ext (congrArg (fun p : Perm (Augmented ds) => p x.val) (matching_square s.matching))

def includeInner (ds : List Cell) : Place ds ≃ Subtype (@isInner ds) where
  toFun x := ⟨.inr x,trivial⟩
  invFun x := match x with
    | ⟨.inr i,_⟩ => i
    | ⟨.inl _,e⟩ => False.elim e
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨u,e⟩
    cases u
    · exact False.elim e
    · rfl

theorem exact_inner_rotation (ds : List Cell) (x : Place ds) :
    prune (duel ds) isInner (includeInner ds x) = includeInner ds (faceForward ds x) := by
  have a : First (duel ds) (@isInner ds) (Sum.inr x) 1 := by
    refine ⟨by decide,?_,?_⟩
    · rw [pow_one,overlay_inner]; trivial
    · intro j hp hj
      omega
  have lenEq := first_length_unique isInner (len_spec (duel ds) isInner (includeInner ds x)) a
  apply Subtype.ext
  rw [prune_spec,lenEq,pow_one]
  rfl

/-- The final chronological map is planar on exactly the original
inner relator slots. All extra and all exterior slots have been erased. -/
theorem final_pruned_euler {ds : List Cell} {es : BandList ds} (s : Stage ds [] es) :
    let p := prune (duel ds) isInner
    let A := finalMate s
    deficit (Nat.card (Orbits p)) es.length
      (Nat.card (Orbits (p*A))) (Nat.card (Mix p A))=0 := by
  have e := prune_euler (duel ds) (bandPerm es) isInner (finalMate s)
    (fun _ => rfl) (final_fixed s) es.length
  rw [← Nat.card_congr (bandMix (duel ds) es s.matching)] at e
  exact e.trans s.planar

theorem exact_inner_seam_planar (hy : yQ=1) :
    ∃ (ds : List Cell) (es : BandList ds) (s : Stage ds [] es),
      Schedule ds (perimeter ds) (baseBands ds) es ∧
      (∀ x, prune (duel ds) isInner (includeInner ds x) = includeInner ds (faceForward ds x)) ∧
      (let p := prune (duel ds) isInner
       let A := finalMate s
       deficit (Nat.card (Orbits p)) es.length
         (Nat.card (Orbits (p*A))) (Nat.card (Mix p A))=0) := by
  obtain ⟨ds,es,h,s⟩ := exact_seam_planar hy
  exact ⟨ds,es,s,h,exact_inner_rotation ds,final_pruned_euler s⟩

#print axioms exact_inner_rotation
#print axioms exact_inner_seam_planar
end AK3.SSeven.FreeCap.Seam
