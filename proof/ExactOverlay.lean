import Rotation

namespace AK3.SSeven.FreeCap.BandOverlay
open Equiv Surgery Scaffold CapSchedule SewnCount

abbrev Original (ds : List Cell) := Old (Boundary ds) (Place ds)
abbrev Augmented (ds : List Cell) := New (Boundary ds) (Place ds)

def attachIndex (ds : List Cell) : Original ds → Occurrence 0 ds
  | .inl j => embed ds j
  | .inr i => ⟨(fromPlace ds i).val,List.mem_append_right _ (fromPlace ds i).property⟩

theorem attachIndex_inj (ds : List Cell) : Function.Injective (attachIndex ds) := by
  intro a b e
  have sep := (List.nodup_append.mp (dart_nodup 0 ds)).2.2
  have e' := congrArg (fun x : Occurrence 0 ds => x.val) e
  rcases a with j|i <;> rcases b with k|l
  · exact congrArg Sum.inl (embed_inj ds e)
  · exact False.elim (sep _ (List.getElem_mem j.isLt) _ (fromPlace ds l).property e')
  · exact False.elim (sep _ (List.getElem_mem k.isLt) _ (fromPlace ds i).property e'.symm)
  · exact congrArg Sum.inr (fromPlace_injective ds (Subtype.ext e'))

theorem attachIndex_surj (ds : List Cell) : Function.Surjective (attachIndex ds) := by
  intro d
  rcases List.mem_append.mp d.property with h|h
  · obtain ⟨j,e⟩ := boundary_iff_mem.mpr h
    exact ⟨.inl j,e⟩
  · obtain ⟨i,e⟩ := fromPlace_surjective ds ⟨d.val,h⟩
    exact ⟨.inr i,Subtype.ext (congrArg (fun x : InnerDart ds => x.val) e)⟩

noncomputable def attachEquiv (ds : List Cell) : Original ds ≃ Occurrence 0 ds :=
  Equiv.ofBijective (attachIndex ds) ⟨attachIndex_inj ds,attachIndex_surj ds⟩

noncomputable def originalMate (ds : List Cell) : Perm (Original ds) :=
  (attachEquiv ds).trans ((scaffoldOpposite 0 ds).trans (attachEquiv ds).symm)

theorem originalMate_twice (ds : List Cell) (d : Original ds) :
    originalMate ds (originalMate ds d)=d := by
  simp only [originalMate,Equiv.trans_apply,Equiv.apply_symm_apply]
  have e (x : Occurrence 0 ds) : scaffoldOpposite 0 ds (scaffoldOpposite 0 ds x) = x :=
    (scaffoldOpposite 0 ds).left_inv x
  rw [e,Equiv.symm_apply_apply]

noncomputable def verticesRotation (ds : List Cell) : Perm (Augmented ds) :=
  rotation (originalMate ds) (perimeter ds).formPerm (faceForward ds)

noncomputable def edgeAfter (ds : List Cell) (tr : List (Boundary ds × Boundary ds)) :
    Perm (Augmented ds) := aug (originalMate ds) (bandPerm tr)

/-- The exact scaffold stays in the extended map, with a fixed vertex
rotation; only the newly added boundary ports are switched. -/
theorem actual_overlay_stage (ds : List Cell) {p : Perm (Boundary ds)}
    {tr : List (Boundary ds×Boundary ds)}
    (h : Safe (readOuter ds) (perimeter ds).formPerm p tr) :
    verticesRotation ds * edgeAfter ds tr = overlay p (faceForward ds) := by
  rw [verticesRotation,edgeAfter,rotation_face _ (originalMate_twice ds),←safe_selects_bands h]

theorem actual_inner_unchanged (ds : List Cell) {p : Perm (Boundary ds)}
    {tr : List (Boundary ds×Boundary ds)}
    (h : Safe (readOuter ds) (perimeter ds).formPerm p tr) (i : Place ds) :
    (verticesRotation ds * edgeAfter ds tr) (.inr i) = .inr (faceForward ds i) := by
  rw [actual_overlay_stage ds h,overlay_inner]

theorem collapse_overlay (hy : yQ=1) :
    ∃ (ds : List Cell) (tr : List (Boundary ds×Boundary ds))
       (p : Perm (Boundary ds)),
      (used tr).Perm (perimeter ds) ∧
      Safe (readOuter ds) (perimeter ds).formPerm p tr ∧
      (∀ i : Place ds, (verticesRotation ds * edgeAfter ds tr) (.inr i) = .inr (faceForward ds i)) ∧
      Nat.card (Orbits (verticesRotation ds * edgeAfter ds tr)) =
        Nat.card (Orbits (verticesRotation ds * edgeAfter ds []))+tr.length := by
  obtain ⟨ds,p,tr,h,_,u,_⟩ := collapse_exterior_schedule hy
  refine ⟨ds,tr,p,u,h,actual_inner_unchanged ds h,?_⟩
  rw [actual_overlay_stage ds h,actual_overlay_stage ds (.done _)]
  exact trace_count _ _ h

#print axioms attachEquiv
#print axioms actual_overlay_stage
#print axioms collapse_overlay
end AK3.SSeven.FreeCap.BandOverlay
