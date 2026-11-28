import SeamForest
import MirrorBoundary
import ExtractException

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Incidence
open Anchored (stable)
open scoped BigOperators

theorem component_one_charge {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es) :
    ∃ (k : Solid ds es) (b : Boundary ds es),
      fTag (duel ds) (retained ds es) b=k ∧ weight es b≠0 ∧
      (∀ j : Boundary ds es, fTag (duel ds) (retained ds es) j=k → j≠b → weight es j=0) ∧
      pieceGap (duel ds) (retained ds es) k=0 ∧
      ∃ i : Place ds, stable i ∧ boundaryOf es i=b := by
  classical
  let _ := Fintype.ofFinite (Boundary ds es)
  have t := partition_forest (duel ds) (retained ds es) (erased ds es)
    (partition_nd s) (partition_planar s)
  change (incidenceGraph (fTag (duel ds) (retained ds es)) (regionTag s)).IsAcyclic at t
  obtain ⟨k,b,h,nz,other⟩ := extract_component _ _ (weight es) t (marked es)
    (-1 : ZMod 5) (by decide) (boundary_balance s sg)
  have stableNd : (used (retained ds es)).Nodup := by
    have e := partition_nd s
    rw [used_append] at e
    exact (List.nodup_append.mp e).1
  have del : gap (duel ds) (retained ds es)=0 :=
    erase_zero _ (List.sublist_append_left _ (erased ds es)) (partition_nd s) (partition_planar s)
  have pk := all_pieces_zero (duel ds) (retained ds es) stableNd del k
  obtain ⟨i,n,_,_,hi,_,tag⟩ := charged_boundary_has_stable s sg b nz
  exact ⟨k,b,h,nz,other,pk,(faceForward ds ^ n) i,hi,tag⟩

/-- From the exact chronological witness, obtain a planar component
with one nonzero literal boundary, and an actual stable side on it.
Other boundaries of that same component have weight zero. -/
theorem collapse_single_literal_boundary (hy : yQ=1) :
    ∃ (ds : List Cell) (es : BandList ds) (k : Solid ds es) (b : Boundary ds es),
      fTag (duel ds) (retained ds es) b=k ∧ weight es b≠0 ∧
      (∀ j : Boundary ds es, fTag (duel ds) (retained ds es) j=k → j≠b → weight es j=0) ∧
      pieceGap (duel ds) (retained ds es) k=0 ∧
      ∃ i : Place ds, stable i ∧ boundaryOf es i=b := by
  obtain ⟨ds,es,history,s⟩ := exact_seam_planar hy
  have sg := scheduled_signed history (stage_initial ds) (signed_base ds)
  obtain ⟨k,b,e,nz,other,planar,hit⟩ := component_one_charge s sg
  exact ⟨ds,es,k,b,e,nz,other,planar,hit⟩

#print axioms component_one_charge
#print axioms collapse_single_literal_boundary
end AK3.SSeven.FreeCap.SeamBoundary
