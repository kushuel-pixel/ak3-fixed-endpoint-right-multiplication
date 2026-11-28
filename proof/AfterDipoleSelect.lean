import LiveSelect

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery
open LiteralMirror ReducedPreparation
open Anchored (stable exceptionRow)
open SeamBoundary (retained)

abbrev keepRows {ds : List Cell} (f g : FaceId ds) (a : FaceId ds) := a≠f ∧ a≠g

theorem after_dipole_live {ds : List Cell} {es : BandList ds}
    (pl : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (f g : FaceId ds) (u : Slot f) (ne : f≠g) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (st : stable ⟨f,u⟩)
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    ∃ out : BandList ds, Live ds (awayRotation f g) out (keepRows f g) := by
  obtain ⟨out,nd,z,sign,keep,noAux,exc⟩ := padded_literal_result pl sg f g u ne i s hf hg st shared
  refine ⟨out,⟨nd,z,sign,keep,noAux,?_,(keep (start (exceptionRow ds))).mp exc⟩⟩
  intro j hj
  simp only [padded_row_step f g ne j,ite_eq_left hj]

/-- The post-splice rotation, bands and live rows are shared by the
planarity and charge assertions. The selected rim is recomputed from
that rotation, without identifying it with any pre-splice rim. -/
theorem actual_dipole_reselect {ds : List Cell} {es : BandList ds}
    (pl : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (f g : FaceId ds) (u : Slot f) (ne : f≠g) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (st : stable ⟨f,u⟩)
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    ∃ (out : BandList ds) (k : Solid (awayRotation f g) out) (b : Rim (awayRotation f g) out),
      Live ds (awayRotation f g) out (keepRows f g) ∧
      fTag (awayRotation f g) (retained ds out) b=k ∧
      rimWeight (awayRotation f g) out (keepRows f g) b≠0 ∧
      (∀ j : Rim (awayRotation f g) out, fTag (awayRotation f g) (retained ds out) j=k →
        j≠b → rimWeight (awayRotation f g) out (keepRows f g) j=0) ∧
      pieceGap (awayRotation f g) (retained ds out) k=0 ∧
      ∃ j : Place ds, keepRows f g j.1 ∧ stable j ∧ rimAt (awayRotation f g) out j=b := by
  obtain ⟨out,hl⟩ := after_dipole_live pl sg f g u ne i s hf hg st shared
  obtain ⟨k,b,tag,nz,other,planar,stablePort⟩ := select_live hl
  exact ⟨out,k,b,hl,tag,nz,other,planar,stablePort⟩

#print axioms after_dipole_live
#print axioms actual_dipole_reselect
end AK3.SSeven.FreeCap.LiveBoundary
