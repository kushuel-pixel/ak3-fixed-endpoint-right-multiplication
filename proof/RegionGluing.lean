import SplitSeam

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery
open Anchored (stable)

theorem fromStage_value {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es) (i : Place ds) :
    (Sum.inr ((fromStage s sg).mate i) : Augmented ds) = bandPerm es (.inr i) :=
  congrArg Subtype.val ((includeInner ds).apply_symm_apply (finalMate s (includeInner ds i)))

theorem coefficient_pair {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (i : Place ds) (u : ¬ stable i) :
    regionOf ds es (.inr i) = regionOf ds es (.inr ((fromStage s sg).mate i)) := by
  let x : Augmented ds := .inr i
  have mem : x∈used es := s.inner_live i
  have target : (Sum.inr ((fromStage s sg).mate i) : Augmented ds) = bandPerm es x := by
    exact fromStage_value s sg i
  obtain ⟨⟨a,b⟩,e,alt⟩ := used_mem.mp mem
  have sig : exactLabel ds b=reflected (exactLabel ds a) := by
    have r := sg a (used_mem.mpr ⟨(a,b),e,.inl rfl⟩)
    rwa [(partners es s.matching a b e).1] at r
  have notT : ¬ (exactLabel ds a).1=1 := by
    rcases alt with alt|alt
    · change x=a at alt
      rw [←alt]; exact u
    · change x=b at alt
      rw [show (exactLabel ds a).1=(exactLabel ds b).1 by rw [sig]; rfl,←alt]
      exact u
  have ee : (a,b)∈erased ds es := by simp [erased,stableBand,e,notT]
  rw [target]
  change regionOf ds es x = regionOf ds es (bandPerm es x)
  rcases alt with e1|e1
  · change x=a at e1
    rw [e1,(partners es s.matching a b e).1]
    exact cls_band _ _ ee
  · change x=b at e1
    rw [e1,(partners es s.matching a b e).2]
    exact (cls_band _ _ ee).symm

theorem region_step_over_coefficient {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (i : Place ds) (u : ¬ stable i) :
    regionOf ds es (.inr i) = regionOf ds es (.inr (faceForward ds i)) := by
  let x : Augmented ds := .inr i
  let y : Augmented ds := bandPerm es x
  have r : regionOf ds es x=regionOf ds es y := by
    simpa only [fromStage_value] using coefficient_pair s sg i u
  have p : bandPerm (full ds es)=bandPerm es :=
    band_perm_order (partition_perm ds es) (partition_nd s)
  have s' := cls_rot (faces (duel ds) (full ds es)) (erased ds es) y
  have e : faces (duel ds) (full ds es) y = .inr (faceForward ds i) := by
    have e := congrArg (fun q : Perm (Augmented ds) => q x) (matching_square s.matching)
    change bandPerm es y=x at e
    unfold faces
    rw [Perm.mul_apply,p,e,overlay_inner]
  exact r.trans (s'.trans (congrArg (regionOf ds es) e))

theorem coefficient_region_forward {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    {i j : Place ds} (r : Seam.CoeffRegion (fromStage s sg) i j) :
    regionOf ds es (.inr i)=regionOf ds es (.inr j) := by
  apply closure_respects _ r
  intro a b h
  cases h with
  | along u => exact region_step_over_coefficient s sg _ u
  | mate u => exact coefficient_pair s sg _ u

#print axioms coefficient_pair
#print axioms coefficient_region_forward
end AK3.SSeven.FreeCap.SeamBoundary
