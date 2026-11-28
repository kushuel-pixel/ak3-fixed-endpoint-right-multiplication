import PaddedEuler

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule Switch BandDeletion

/-- Concrete output on the original index type. Only the two face
cycles and their signed slots are removed; all other original
labels and active ports are kept. Inactive rows are padded as
isolated points for reuse of a finite boundary proof. -/
theorem padded_literal_result {ds : List Cell} {es : BandList ds}
    (pl : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (f g : FaceId ds) (u : Slot f) (ne : f≠g) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (st : Anchored.stable ⟨f,u⟩)
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    ∃ out : BandList ds, (used out).Nodup ∧ gap (awayRotation f g) out=0 ∧
      Signed (exactLabel ds) out ∧
      (∀ x : Place ds, (Sum.inr x : Augmented ds)∈used out ↔ x.1≠f ∧ x.1≠g) ∧
      (∀ x : Surgery.Boundary ds × Bool, (Sum.inl x : Augmented ds)∉used out) ∧
      (Sum.inr (start (Anchored.exceptionRow ds)) : Augmented ds)∈used out := by
  obtain ⟨rest,out,nd,gone,pull,steps,sign,z,_,_,_⟩ :=
    actual_literal_removal pl sg f g ne u i s hf hg st shared
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  have non := actual_tasks_nonempty f g u i s hf hg
  have fix : ∀ d∈nested (boxesOf f g u), awayRotation f g d=d :=
    fun d h => away_fixes ne d ((exact_removed_support f g u opp non d).mp h)
  refine ⟨out,nd,padded_from_pruned (awayRotation f g) _ out nd fix gone z,sign,?_,?_,?_⟩
  · intro x
    constructor
    · intro m
      exact (outside_inner_iff f g u opp non x).mp (fun h => gone _ h m)
    · intro hx
      let d : Outside (boxesOf f g u) := ⟨.inr x,(outside_inner_iff f g u opp non x).mpr hx⟩
      exact (actual_support_preserved f g u opp non pull steps d).mpr (pl.inner_live x)
  · intro x h
    let d : Outside (boxesOf f g u) := ⟨.inl x,by
      rw [exact_removed_support f g u opp non]
      rintro (a|b)
      · obtain ⟨_,c⟩ := (clock_mem f _).mp a
        cases c
      · obtain ⟨_,c⟩ := (clock_mem g _).mp b
        cases c⟩
    have old := (actual_support_preserved f g u opp non pull steps d).mp h
    rcases x with ⟨j,t⟩
    cases t
    · exact List.not_mem_nil ((pl.original_live j).mp old)
    · exact pl.extra_free j old
  · exact (surviving_exception_active pl f g u i s hf hg pull steps).1

#print axioms padded_literal_result
end AK3.SSeven.FreeCap.ReducedPreparation
