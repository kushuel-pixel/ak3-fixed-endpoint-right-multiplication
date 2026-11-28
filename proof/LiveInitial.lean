import LiveCornerSeal

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery
open Anchored (stable)
open SeamBoundary (retained)

theorem live_of_stage {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es) :
    Live ds (duel ds) es (fun _ => True) := by
  refine ⟨s.matching,s.planar,sg,fun i => ⟨fun _ => trivial,fun _ => s.inner_live i⟩,?_,?_,trivial⟩
  · rintro ⟨j,t⟩
    cases t
    · intro h
      exact List.not_mem_nil ((s.original_live j).mp h)
    · exact s.extra_free j
  · intro i _
    exact overlay_inner _ _ _

/-- The genuine initial construction and the post-removal construction
use the same literal-corner selector. -/
theorem initial_literal_component (hy : yQ=1) :
    ∃ (ds : List Cell) (es : BandList ds) (k : Solid (duel ds) es) (b : Rim (duel ds) es),
      Live ds (duel ds) es (fun _ => True) ∧
      fTag (duel ds) (retained ds es) b=k ∧ cornerSum (fun _ => True) b≠0 ∧
      (∀ j : Rim (duel ds) es, fTag (duel ds) (retained ds es) j=k →
        j≠b → cornerSum (fun _ => True) j=0) ∧
      pieceGap (duel ds) (retained ds es) k=0 ∧
      ∃ j : Place ds, stable j ∧ rimAt (duel ds) es j=b := by
  obtain ⟨ds,es,history,s⟩ := exact_seam_planar hy
  have sg := scheduled_signed history (stage_initial ds) (signed_base ds)
  have hl := live_of_stage s sg
  obtain ⟨k,b,h,nz,other,planar,j,_,st,jb⟩ := select_live hl
  refine ⟨ds,es,k,b,hl,h,?_,?_,planar,j,st,jb⟩
  · simpa only [cornerSum_eq hl b] using nz
  · intro j jt jne
    simpa only [cornerSum_eq hl j] using other j jt jne

#print axioms initial_literal_component
end AK3.SSeven.FreeCap.LiveBoundary
