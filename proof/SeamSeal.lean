import SeamDemandSeal

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandDeletion BandOverlay SlotPrune Switch SewnCount CapSchedule ScaffoldBands

/-- The chronological sewn diagram simultaneously has the exact inner
face rotation, Euler deficit zero, and a genuine coefficient-gap
endpoint in the exceptional region. No comparison with a separately
chosen cap matching is needed: all these statements use the same bands. -/
theorem exact_inner_planar_demand (hy : yQ=1) :
    ∃ (ds : List Cell) (es : BandList ds) (s : Stage ds [] es)
      (sg : Signed (exactLabel ds) es),
      Schedule ds (perimeter ds) (baseBands ds) es ∧
      (let p := prune (duel ds) isInner
       let A := finalMate s
       deficit (Nat.card (Orbits p)) es.length
         (Nat.card (Orbits (p*A))) (Nat.card (Mix p A))=0) ∧
      ∃ q : Place ds, Anchored.stable q ∧
        CoeffRegion (fromStage s sg) (start (Anchored.exceptionRow ds)) q := by
  obtain ⟨ds,es,tr,s⟩ := exact_seam_planar hy
  have sg := scheduled_signed tr (stage_initial ds) (signed_base ds)
  exact ⟨ds,es,s,sg,tr,final_pruned_euler s,collapse_literal_gap (fromStage s sg)⟩

#print axioms exact_inner_planar_demand
end AK3.SSeven.FreeCap.Seam
