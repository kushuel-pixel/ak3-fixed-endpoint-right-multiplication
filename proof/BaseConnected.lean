import AugmentedList

namespace AK3.SSeven.FreeCap.ScaffoldBands
open Equiv CapSchedule Scaffold BandOverlay BandDeletion SewnCount Surgery

theorem inner_flip_outer (i : Nat) (ds : List Cell) (d : Dart)
    (m : d∈(inner i ds).flatten) : d.flip∈outer i ds := by
  induction ds generalizing i with
  | nil =>
    have e : d=exc.flip := by simpa [inner] using m
    subst d
    simp [outer,Dart.flip_flip]
  | cons c ds ih =>
    change d∈ back (rim i c) ++ (inner (i+1) ds).flatten at m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨e,em,rfl⟩ := List.mem_map.mp a
      have eh : e∈rim i c := List.mem_reverse.mp em
      simp [outer,block,eh,Dart.flip_flip]
    · exact List.mem_append_right _ (ih (i+1) a)

noncomputable abbrev BaseComp (ds : List Cell) := comp (verticesRotation ds) (baseBands ds)

theorem base_outer_connected (ds : List Cell) (a b : Boundary ds) :
    (BaseComp ds).r (port a) (port b) := by
  apply face_within
  rw [base_faces]
  exact overlay_port_reaches _ _ (form_same (List.nodup_finRange _)
    (by simp) (by simp))

theorem base_original_to_port (ds : List Cell) (a : Boundary ds) :
    (BaseComp ds).r (original a) (port a) := by
  apply face_within
  refine ⟨1,?_⟩
  rw [zpow_one,base_faces,overlay_original]

theorem base_inner_to_outer (ds : List Cell) (i : Place ds) :
    ∃ j : Boundary ds, (BaseComp ds).r (.inr i) (original j) := by
  let d : Occurrence 0 ds := attachIndex ds (.inr i)
  have out : (scaffoldOpposite 0 ds d).val∈outer 0 ds :=
    inner_flip_outer 0 ds _ (fromPlace ds i).property
  obtain ⟨j,e⟩ := boundary_iff_mem.mpr out
  have ij : originalMate ds (.inr i)=.inl j := by
    apply (attachEquiv ds).injective
    have e' : attachEquiv ds (originalMate ds (.inr i))=scaffoldOpposite 0 ds d := by
      simp only [originalMate,Equiv.trans_apply,Equiv.apply_symm_apply]
      rfl
    exact e'.trans e.symm
  have h : edgeAfter ds [] (.inr i)=original j := by
    change edgeAfter ds [] (addPorts (.inl (.inr i)))=_
    rw [edgeAfter,aug_lift,ij]
    rfl
  have eq := cls_product (verticesRotation ds) (baseBands ds) (baseBands ds)
    (fun _ h => h) (Sum.inr i)
  rw [base_band_perm ds,h] at eq
  exact ⟨j,Quotient.exact eq.symm⟩

theorem augmented_base_connected (ds : List Cell) (target : Boundary ds) (a : Augmented ds) :
    (BaseComp ds).r a (port target) := by
  let S := BaseComp ds
  rcases a with ⟨j,k⟩|i
  · cases k
    · exact S.iseqv.trans (base_original_to_port ds j) (base_outer_connected ds j target)
    · exact base_outer_connected ds j target
  · obtain ⟨j,e⟩ := base_inner_to_outer ds i
    exact S.iseqv.trans e (S.iseqv.trans (base_original_to_port ds j)
      (base_outer_connected ds j target))

theorem base_component_one (ds : List Cell) :
    Nat.card (Quotient (BaseComp ds))=1 := by
  have pos : 0<(outer 0 ds).length := by
    have eq := congrArg List.length (outer_letters 0 ds)
    simp [letters] at eq
    omega
  let j : Boundary ds := ⟨0,pos⟩
  let c := cls (verticesRotation ds) (baseBands ds) (port j)
  let e : Quotient (BaseComp ds) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => c
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ a => exact Quotient.sound ((BaseComp ds).iseqv.symm (augmented_base_connected ds j a))
      right_inv := fun _ => Subsingleton.elim _ _ }
  rw [Nat.card_congr e,Nat.card_fin]

#print axioms base_inner_to_outer
#print axioms base_component_one
end AK3.SSeven.FreeCap.ScaffoldBands
