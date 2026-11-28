import DualCount
import RegionCharges

namespace AK3.SSeven.FreeCap.Incidence
open Equiv SewnCount BandDeletion BandOverlay CapSchedule Surgery CoeffErasure FaceRegions
open AK3.SSeven.FreeCap.Region (chargeAt projectCharges charge_append)

abbrev LocalBoundary (ds : List Cell) (tr : List (BPair ds)) :=
  Orbits (keptFaces ds tr)

noncomputable def boundaryToRegion (ds : List Cell) (tr : List (BPair ds))
    (all : (used tr).Perm (perimeter ds)) :
    LocalBoundary ds tr → GlobalRegion ds tr :=
  Quotient.lift (fun d => cls (fullFaces ds tr) (deleted ds tr) d) (by
    intro a b h
    apply Quotient.sound
    rw [exact_global_regions ds all]
    exact Switch.same_from_step (cls_rot (keptFaces ds tr) (deleted ds tr)) h
      |> Quotient.exact)

noncomputable def localUnit (ds : List Cell) (tr : List (BPair ds)) (i : Boundary ds) :
    LocalBoundary ds tr × ZMod 5 :=
  (Quotient.mk _ (port i),residue (readOuter ds i))

noncomputable def exceptionalBoundary (ds : List Cell) (tr : List (BPair ds)) :
    LocalBoundary ds tr := Quotient.mk _ (.inr (start (exceptionFace ds)))

noncomputable def boundaryEvents (ds : List Cell) (tr : List (BPair ds)) :
    List (LocalBoundary ds tr × ZMod 5) :=
  (exceptionalBoundary ds tr,1) ::
    (dropCoeff ds tr).flatMap (fun e => [localUnit ds tr e.1,localUnit ds tr e.2])

theorem boundary_events_exact (ds : List Cell) (tr : List (BPair ds))
    (all : (used tr).Perm (perimeter ds)) :
    projectCharges (boundaryToRegion ds tr all) (boundaryEvents ds tr) =
      (markedRegion ds tr,1)::coefficientEvents ds tr := by
  unfold projectCharges boundaryEvents coefficientEvents
  rw [List.map_cons,List.map_flatMap]
  rfl

open scoped Classical in
theorem region_charge_from_boundaries (ds : List Cell) {tr : List (BPair ds)}
    {p q : Perm (Boundary ds)} (safe : Safe (readOuter ds) p q tr)
    (all : (used tr).Perm (perimeter ds)) (r : GlobalRegion ds tr) :
    chargeAt r (projectCharges (boundaryToRegion ds tr all) (boundaryEvents ds tr)) =
      if r=markedRegion ds tr then (1:ZMod 5) else 0 := by
  rw [boundary_events_exact ds tr all]
  exact marked_charge_after_erasure ds safe r

#print axioms boundaryToRegion
#print axioms boundary_events_exact
#print axioms region_charge_from_boundaries
end AK3.SSeven.FreeCap.Incidence
