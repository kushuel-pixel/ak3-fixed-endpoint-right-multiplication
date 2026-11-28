import LiveCorners
import AfterDipoleSelect

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery
open LiteralMirror ReducedPreparation
open Anchored (stable)
open SeamBoundary (retained)
open scoped Classical BigOperators

noncomputable def cornerSum {ds : List Cell} {p : Perm (Augmented ds)} {out : BandList ds}
    (live : FaceId ds → Prop) (b : Rim p out) : ZMod 5 :=
  letI := Fintype.ofFinite (LiveStable live)
  ∑ q : LiveStable live, if rimAt p out q.val=b then cornerWeight live q else 0

theorem cornerSum_eq {ds : List Cell} {p : Perm (Augmented ds)} {out : BandList ds}
    {live : FaceId ds → Prop} (s : Live ds p out live) (b : Rim p out) :
    cornerSum live b=rimWeight p out live b := by
  unfold cornerSum
  exact @live_rim_is_literal_corners ds p out live s (Fintype.ofFinite (LiveStable live)) b

/-- A planar surviving component has exactly one nonzero literal
corner sum after actual removal of the specified original dipole. -/
theorem actual_dipole_corner_component {ds : List Cell} {es : BandList ds}
    (pl : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (f g : FaceId ds) (u : Slot f) (ne : f≠g) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (st : stable ⟨f,u⟩)
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    ∃ (out : BandList ds) (k : Solid (awayRotation f g) out) (b : Rim (awayRotation f g) out),
      Live ds (awayRotation f g) out (keepRows f g) ∧
      fTag (awayRotation f g) (retained ds out) b=k ∧
      cornerSum (keepRows f g) b≠0 ∧
      (∀ j : Rim (awayRotation f g) out, fTag (awayRotation f g) (retained ds out) j=k →
        j≠b → cornerSum (keepRows f g) j=0) ∧
      pieceGap (awayRotation f g) (retained ds out) k=0 ∧
      ∃ j : Place ds, keepRows f g j.1 ∧ stable j ∧ rimAt (awayRotation f g) out j=b := by
  obtain ⟨out,k,b,hl,tag,nz,other,planar,stablePort⟩ :=
    actual_dipole_reselect pl sg f g u ne i s hf hg st shared
  refine ⟨out,k,b,hl,tag,?_,?_,planar,stablePort⟩
  · simpa only [cornerSum_eq hl b] using nz
  · intro j jt jne
    simpa only [cornerSum_eq hl j] using other j jt jne

#print axioms actual_dipole_corner_component
end AK3.SSeven.FreeCap.LiveBoundary
