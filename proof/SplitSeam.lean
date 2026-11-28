import SeamSeal
import DualCount

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus
open Incidence (dual_delete_face partition_boundary_count)

def stableBand (ds : List Cell) (e : Augmented ds × Augmented ds) : Bool :=
  decide ((exactLabel ds e.1).1 = 1)

def retained (ds : List Cell) (es : BandList ds) : BandList ds :=
  es.filter (stableBand ds)

def erased (ds : List Cell) (es : BandList ds) : BandList ds :=
  es.filter fun e => !(stableBand ds e)

abbrev full (ds : List Cell) (es : BandList ds) := retained ds es ++ erased ds es

theorem partition_perm (ds : List Cell) (es : BandList ds) :
    (full ds es).Perm es := by
  exact List.filter_append_perm (stableBand ds) es

theorem partition_nd {ds : List Cell} {es : BandList ds} (s : Stage ds [] es) :
    (used (full ds es)).Nodup :=
  (used_perm (partition_perm ds es)).nodup_iff.mpr s.matching

theorem partition_planar {ds : List Cell} {es : BandList ds} (s : Stage ds [] es) :
    gap (duel ds) (full ds es)=0 :=
  (gap_perm _ (partition_perm ds es) (partition_nd s)).trans s.planar

abbrev Region (ds : List Cell) (es : BandList ds) :=
  Components (faces (duel ds) (full ds es)) (erased ds es)

abbrev Boundary (ds : List Cell) (es : BandList ds) := Orbits (faces (duel ds) (retained ds es))

abbrev Solid (ds : List Cell) (es : BandList ds) := Components (duel ds) (retained ds es)

abbrev regionOf (ds : List Cell) (es : BandList ds) :=
  cls (faces (duel ds) (full ds es)) (erased ds es)

def regionTag {ds : List Cell} {es : BandList ds} (s : Stage ds [] es) :
    Boundary ds es → Region ds es :=
  Quotient.lift (regionOf ds es) (fun _ _ h => Quotient.sound
    (face_within _ _ ((dual_delete_face _ _ _ (partition_nd s)).symm ▸ h)))

theorem boundary_count {ds : List Cell} {es : BandList ds} (s : Stage ds [] es) :
    Nat.card (Boundary ds es) + Nat.card (Components (duel ds) (full ds es)) =
      Nat.card (Solid ds es) + Nat.card (Region ds es) :=
  partition_boundary_count (duel ds) (retained ds es) (erased ds es)
    (partition_nd s) (partition_planar s)

#print axioms regionTag
#print axioms boundary_count
end AK3.SSeven.FreeCap.SeamBoundary
