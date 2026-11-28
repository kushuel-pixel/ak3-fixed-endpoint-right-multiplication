import AnchoredDemand

namespace AK3.SSeven.FreeCap.Anchored
open Equiv SewnCount Vertex Scaffold CoeffErasure
open scoped BigOperators

/-- A literal coefficient occurrence on a genuine original face lies
in the exception region, with a first stable slot in that same gap.
No artificial isolated boundary can account for this contribution. -/
theorem literal_demand_witness {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    ∃ (p : Place ds) (n : Nat), ¬ stable p ∧ rowHasStable p.1 ∧
      CoeffRegion h (start (exceptionRow ds)) p ∧
      stable ((faceForward ds ^ n) p) ∧
      (∀ i < n, ¬ stable ((faceForward ds ^ i) p)) ∧
      CoeffRegion h p ((faceForward ds ^ n) p) := by
  classical
  let root := start (exceptionRow ds)
  have ex : ∃ p : Place ds, ¬ stable p ∧ rowHasStable p.1 ∧ CoeffRegion h root p := by
    by_contra! no
    have dz : ∀ f : FaceId ds, (if rowHasStable f then
        ∑ i : Slot f, demand h root ⟨f,i⟩ else 0) = 0 := by
      intro f
      by_cases hf : rowHasStable f
      · simp only [hf,ite_true]
        apply Finset.sum_eq_zero
        intro i _
        by_cases st : stable (⟨f,i⟩ : Place ds)
        · simp [demand,st]
        · simp [demand,st,no ⟨f,i⟩ st hf]
      · simp [hf]
    have c := relator_demand h
    change (∑ f : FaceId ds, (if rowHasStable f then
        ∑ i : Slot f, demand h root ⟨f,i⟩ else 0)) = _ at c
    rw [Finset.sum_eq_zero (fun f _ => dz f)] at c
    exact (by decide : (0 : ZMod 5) ≠ -1) c
  obtain ⟨p,non,hit,region⟩ := ex
  obtain ⟨i,hi⟩ := hit
  obtain ⟨n,st,min,eq⟩ := literal_gap_right_endpoint h p ⟨⟨p.1,i⟩,rfl,hi⟩
  exact ⟨p,n,non,⟨i,hi⟩,region,st,min,eq⟩

theorem collapse_literal_gap {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    ∃ q : Place ds, stable q ∧ CoeffRegion h (start (exceptionRow ds)) q := by
  obtain ⟨p,n,_,_,region,st,_,gap⟩ := literal_demand_witness h
  exact ⟨_,st,.trans _ _ _ region gap⟩

#print axioms literal_demand_witness
#print axioms collapse_literal_gap
end AK3.SSeven.FreeCap.Anchored
