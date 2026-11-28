import ExtractException

namespace AK3.SSeven.FreeCap.Incidence
open Equiv SewnCount BandDeletion BandOverlay CapSchedule Surgery CoeffErasure ComponentCensus
open AK3.SSeven.FreeCap.Region (chargeAt)

theorem collapse_exception_component (hy : yQ=1) :
    ∃ (ds : List Cell) (tr : List (BPair ds))
      (k : Components (verticesRotation ds) (StableSides ds tr))
      (b : LocalBoundary ds tr),
      pieceGap (verticesRotation ds) (StableSides ds tr) k=0 ∧
      fTag (verticesRotation ds) (StableSides ds tr) b=k ∧
      chargeAt b (boundaryEvents ds tr)≠0 ∧
      ∀ i : LocalBoundary ds tr, fTag (verticesRotation ds) (StableSides ds tr) i=k →
        i≠b → chargeAt i (boundaryEvents ds tr)=0 := by
  classical
  obtain ⟨ds,q,tr,safe,all,z⟩ := BaseZero.collapse_seam_zero hy
  have nz : (1:ZMod 5)≠0 := by decide +kernel
  obtain ⟨k,b,loc,nz',unique⟩ := extract_component
    (fTag (verticesRotation ds) (StableSides ds tr)) (boundaryToRegion ds tr all)
    (fun b => chargeAt b (boundaryEvents ds tr))
    (exact_incidence_tree ds tr all safe).isAcyclic (markedRegion ds tr) _ nz
    (actual_boundary_census ds safe all)
  exact ⟨ds,tr,k,b,stable_pieces_zero ds all z k,loc,nz',unique⟩

#print axioms collapse_exception_component
end AK3.SSeven.FreeCap.Incidence
