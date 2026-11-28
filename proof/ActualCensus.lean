import BandCensus

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv SewnCount Switch BandDeletion SlotPrune ScaffoldBands BandOverlay CapSchedule Surgery

theorem relabel_mate {D X : Type} [DecidableEq D] [DecidableEq X] (e : D≃X)
    (tr : List (D×D)) (nd : (used tr).Nodup) :
    bandPerm (onPairs e tr) = e.symm.trans ((bandPerm tr).trans e) := by
  have n : (used (onPairs e tr)).Nodup := by
    rw [used_onPairs,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact nd.imp (fun ne eq => ne (e.injective eq))
  apply pointwise_band n
  · intro p h
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,y⟩ := partners tr nd a b m
    simp [x,y]
  · intro y hm
    obtain ⟨x,rfl⟩ := e.surjective y
    have notMem : x∉used tr := by
      intro h
      apply hm
      rw [used_onPairs]
      exact List.mem_map_of_mem h
    simp [unused_band tr x notMem]

noncomputable def actualRotation (ds : List Cell) : Perm (Subtype (extra ds)) :=
  prune (verticesRotation ds) (extra ds)

noncomputable def actualBands (ds : List Cell) (tr : List (Boundary ds×Boundary ds)) :
    List (Subtype (extra ds) × Subtype (extra ds)) := onPairs (portEquiv ds) tr

theorem actual_distinct (ds : List Cell) {tr : List (Boundary ds×Boundary ds)}
    (all : (used tr).Perm (perimeter ds)) :
    (used (actualBands ds tr)).Nodup := by
  have n := all.nodup_iff.mpr (List.nodup_finRange _)
  rw [actualBands,used_onPairs,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact n.imp (fun ne eq => ne ((portEquiv ds).injective eq))

theorem actual_gap (ds : List Cell) (tr : List (Boundary ds×Boundary ds))
    (all : (used tr).Perm (perimeter ds)) :
    gap (actualRotation ds) (actualBands ds tr) =
      deficit (Nat.card (Orbits (actualRotation ds))) tr.length
       (Nat.card (Orbits (actualRotation ds * mateOnPorts ds tr)))
       (Nat.card (Mix (actualRotation ds) (mateOnPorts ds tr))) := by
  have op : bandPerm (actualBands ds tr) = mateOnPorts ds tr :=
    relabel_mate (portEquiv ds) tr (all.nodup_iff.mpr (List.nodup_finRange _))
  unfold gap faces
  rw [Nat.card_congr (bandMix _ _ (actual_distinct ds all)),op]
  simp [actualBands,onPairs]

theorem collapse_components_ready (h : yQ=1) :
    ∃ (ds : List Cell) (tr : List (Boundary ds×Boundary ds)),
      (used (actualBands ds tr)).Nodup ∧ gap (actualRotation ds) (actualBands ds tr)=0 := by
  obtain ⟨ds,tr,all,h⟩ := collapse_pruned_zero h
  exact ⟨ds,tr,actual_distinct ds all,(actual_gap ds tr all).trans h⟩

#print axioms collapse_components_ready
end AK3.SSeven.FreeCap.ComponentCensus
