import ScaffoldList

namespace AK3.SSeven.FreeCap.ScaffoldBands
open Equiv CapSchedule Scaffold BandOverlay BandDeletion SewnCount Surgery

noncomputable def oldToNew (ds : List Cell) (d : Occurrence 0 ds) : Augmented ds :=
  addPorts (.inl ((attachEquiv ds).symm d))

noncomputable def baseBands (ds : List Cell) : List (Augmented ds × Augmented ds) :=
  onPairs (oldToNew ds) (scaffoldPairs 0 ds)

theorem oldToNew_inj (ds : List Cell) : Function.Injective (oldToNew ds) := by
  intro x y e
  exact (attachEquiv ds).symm.injective (Sum.inl.inj (addPorts.injective e))

theorem base_used_exact (ds : List Cell) (d : Augmented ds) :
    d∈used (baseBands ds) ↔ ∃ v, d=oldToNew ds v := by
  rw [baseBands,used_onPairs]
  constructor
  · rintro h
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    exact ⟨x,e.symm⟩
  · rintro ⟨v,rfl⟩
    exact List.mem_map_of_mem (scaffold_ports_all 0 ds v)

theorem base_unique (ds : List Cell) : (used (baseBands ds)).Nodup := by
  rw [baseBands,used_onPairs,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (scaffold_ports_distinct 0 ds).imp (fun ne eq => ne (oldToNew_inj ds eq))

theorem base_band_perm (ds : List Cell) :
    bandPerm (baseBands ds)=edgeAfter ds [] := by
  apply pointwise_band (base_unique ds)
  · intro e m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    have q := scaffold_pair_rule 0 ds p mp
    have step (d : Occurrence 0 ds) :
        edgeAfter ds [] (oldToNew ds d)=oldToNew ds (scaffoldOpposite 0 ds d) := by
      rw [edgeAfter,oldToNew,aug_lift,originalMate]
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
      rfl
    change edgeAfter ds [] (oldToNew ds p.1)=oldToNew ds p.2 ∧
      edgeAfter ds [] (oldToNew ds p.2)=oldToNew ds p.1
    rw [step,step,q.1,q.2]
    exact ⟨rfl,rfl⟩
  · intro x h
    obtain ⟨y,rfl⟩ := addPorts.surjective x
    rcases y with d|b
    · exact False.elim (h ((base_used_exact ds _).mpr
        ⟨(attachEquiv ds) d,by rw [oldToNew,Equiv.symm_apply_apply]⟩))
    · change edgeAfter ds [] (port b)=port b
      rfl

theorem base_faces (ds : List Cell) :
    faces (verticesRotation ds) (baseBands ds)=
      overlay (perimeter ds).formPerm (faceForward ds) := by
  unfold faces
  rw [base_band_perm]
  exact actual_overlay_stage ds (.done _)

theorem augmented_distinct (ds : List Cell) {tr : List (Boundary ds×Boundary ds)}
    (h : (used tr).Perm (perimeter ds)) :
    (used (baseBands ds ++ (bandPorts tr : List (Augmented ds×Augmented ds)))).Nodup := by
  have n := h.nodup_iff.mpr (List.nodup_finRange _)
  have bp : (bandPorts tr : List (Augmented ds×Augmented ds)) =
    onPairs (port : Boundary ds → Augmented ds) tr := rfl
  rw [used_append,bp,used_onPairs,List.nodup_append]
  refine ⟨base_unique ds,?_,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact n.imp (fun ne eq => ne (congrArg Prod.fst (Sum.inl.inj eq)))
  · intro a ha b hb e
    obtain ⟨o,eo⟩ := (base_used_exact ds a).mp ha
    obtain ⟨j,_,ej⟩ := List.mem_map.mp hb
    have eq : addPorts (.inl ((attachEquiv ds).symm o)) = addPorts (.inr j) :=
      eo.symm.trans (e.trans ej.symm)
    exact Sum.inl_ne_inr (addPorts.injective eq)

theorem actual_safe_erase (ds : List Cell)
    {tr : List (Boundary ds×Boundary ds)} {p : Perm (Boundary ds)}
    (usedAll : (used tr).Perm (perimeter ds))
    (safe : Safe (readOuter ds) (perimeter ds).formPerm p tr)
    (baseZero : gap (verticesRotation ds) (baseBands ds)=0) :
    gap (verticesRotation ds) (bandPorts tr)=0 := by
  exact safe_then_erase _ (trace_lift (faceForward ds) _ (fun i => (fromPlace ds i).val.letter) safe)
    (base_faces ds) baseZero (augmented_distinct ds usedAll) (List.sublist_append_right _ _)

#print axioms base_band_perm
#print axioms augmented_distinct
#print axioms actual_safe_erase
end AK3.SSeven.FreeCap.ScaffoldBands
