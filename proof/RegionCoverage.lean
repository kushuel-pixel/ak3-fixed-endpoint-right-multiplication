import ExactRegions

namespace AK3.SSeven.FreeCap.FaceRegions
open Equiv SewnCount SlotPrune Switch BandOverlay BandDeletion CapSchedule ScaffoldBands Surgery Scaffold ComponentCensus

theorem inner_mate_outer (ds : List Cell) (i : Place ds) :
    ∃ j : Boundary ds, removed ds (.inr i)=original j := by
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
  refine ⟨j,?_⟩
  change aug (originalMate ds) 1 (addPorts (.inl (.inr i)))=_
  rw [aug_lift,ij]
  rfl

theorem every_region_has_port (ds : List Cell) {tr : List (Boundary ds×Boundary ds)}
    {p : Perm (Boundary ds)} (h : Safe (readOuter ds) (perimeter ds).formPerm p tr)
    (x : Augmented ds) :
    ∃ j : Boundary ds,
      mrep (fullFaces ds tr) (removed ds) x = mrep (fullFaces ds tr) (removed ds) (port j) := by
  have outer_to_port (a : Boundary ds) :
      mrep (fullFaces ds tr) (removed ds) (original a) = mrep (fullFaces ds tr) (removed ds) (port a) := by
    apply Quot.sound
    apply Or.inl
    refine ⟨1,?_⟩
    rw [zpow_one,fullFaces,actual_overlay_stage ds h,overlay_original]
  rcases x with ⟨a,b⟩|i
  · cases b
    · exact ⟨a,outer_to_port a⟩
    · exact ⟨a,rfl⟩
  · obtain ⟨j,e⟩ := inner_mate_outer ds i
    have join : mrep (fullFaces ds tr) (removed ds) (.inr i) =
        mrep (fullFaces ds tr) (removed ds) (original j) := Quot.sound (.inr e)
    exact ⟨j,join.trans (outer_to_port j)⟩

theorem region_covered_by_pruned_boundaries (ds : List Cell)
    {tr : List (Boundary ds×Boundary ds)} {p : Perm (Boundary ds)}
    (all : (used tr).Perm (perimeter ds))
    (h : Safe (readOuter ds) (perimeter ds).formPerm p tr) :
    Function.Surjective (reducedFaceRegion ds tr all) := by
  intro r
  induction r using Quot.ind with
  | _ x =>
    obtain ⟨j,e⟩ := every_region_has_port ds h x
    exact ⟨Quotient.mk _ (portEquiv ds j),e.symm⟩

/-- Each indexed signed cell face has a region with at least one actual
boundary of the pruned diagram. This also applies to the final, exceptional
one-letter face, without the claim that its region is a single boundary. -/
theorem original_face_has_pruned_boundary (ds : List Cell)
    {tr : List (Boundary ds×Boundary ds)} {p : Perm (Boundary ds)}
    (all : (used tr).Perm (perimeter ds))
    (h : Safe (readOuter ds) (perimeter ds).formPerm p tr)
    (f : FaceId ds) :
    ∃ b, reducedFaceRegion ds tr all b=innerRegion ds tr f :=
  region_covered_by_pruned_boundaries ds all h _

#print axioms every_region_has_port
#print axioms original_face_has_pruned_boundary
end AK3.SSeven.FreeCap.FaceRegions
