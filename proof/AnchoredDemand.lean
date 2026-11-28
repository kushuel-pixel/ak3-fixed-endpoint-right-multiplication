import AnchoredGaps

namespace AK3.SSeven.FreeCap.Anchored
open Equiv SewnCount Vertex Scaffold CoeffErasure
open scoped BigOperators

def rowHasStable {ds : List Cell} (f : FaceId ds) : Prop :=
  ∃ i : Slot f, stable ⟨f,i⟩

theorem exception_has_no_stable (ds : List Cell) :
    ¬ rowHasStable (exceptionRow ds) := by
  rintro ⟨i,hi⟩
  have len : (rowWord (exceptionRow ds)).length=1 := by simp [exception_read_inner]
  have ib : i.val < (rowWord (exceptionRow ds)).length := by simp [rowWord,letters]
  have iz : i.val=0 := by omega
  have hr := slot_read (exceptionRow ds) i
  have hr' := congrArg some hr
  rw [←List.getElem?_eq_getElem ib,exception_read_inner,iz] at hr'
  have r : read ⟨exceptionRow ds,i⟩ = c := Option.some.inj hr'
  rw [stable,r] at hi
  exact (by decide : c.1 ≠ 1) hi

noncomputable def demand {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (root : Place ds) (p : Place ds) :
    ZMod 5 := by
  classical
  exact if ¬ stable p ∧ CoeffRegion h root p then residue (read p) else 0

theorem demand_mate {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (root p : Place ds) :
    demand h root (opposite h p) = -demand h root p := by
  classical
  by_cases st : stable p
  · simp [demand,st,(stable_mate h p).mpr st]
  · have sn : ¬ stable (opposite h p) := fun v => st ((stable_mate h p).mp v)
    have e : CoeffRegion h p (opposite h p) := .rel _ _ (.mate p st)
    have same : CoeffRegion h root (opposite h p) ↔ CoeffRegion h root p :=
      ⟨fun a => .trans _ _ _ a (.symm _ _ e),fun a => .trans _ _ _ a e⟩
    by_cases here : CoeffRegion h root p <;>
      simp [demand,sn,st,same,here,residue_mate]

theorem demand_zero {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (root : Place ds) :
    (∑ p : Place ds, demand h root p)=0 := by
  let z : ZMod 5 := ∑ p : Place ds, demand h root p
  have e : z = -z := calc
    _ = ∑ p : Place ds, demand h root (opposite h p) :=
      (Fintype.sum_equiv (opposite h) _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [demand_mate,Finset.sum_neg_distrib,z]
  have twice : (2 : ZMod 5)*z=0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr e
  change z = 0
  calc
    z = ((3 : ZMod 5)*2)*z := by rw [show (3 : ZMod 5)*2=1 by decide,one_mul]
    _ = 0 := by rw [mul_assoc,twice,mul_zero]

open scoped Classical in
theorem demand_empty_row {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (root : Place ds) (f : FaceId ds)
    (no : ¬ rowHasStable f) :
    (∑ i : Slot f, demand h root ⟨f,i⟩) =
      if CoeffRegion h root (start f) then wordResidue (rowWord f) else 0 := by
  classical
  have same (i : Slot f) : CoeffRegion h root ⟨f,i⟩ ↔ CoeffRegion h root (start f) := by
    have e := unhit_face_one_region h (start f) ⟨f,i⟩ rfl (fun j v => no ⟨j,v⟩)
    exact ⟨fun a => .trans _ _ _ a (.symm _ _ e),fun a => .trans _ _ _ a e⟩
  by_cases here : CoeffRegion h root (start f)
  · simp [demand,same,here,(show ∀ i : Slot f, ¬ stable ⟨f,i⟩ from fun i v => no ⟨i,v⟩),
      row_residue_sum]
  · simp [demand,same,here]

open scoped Classical in
/-- On the exact exception coefficient region, the genuine relator
faces contribute -1 mod 5. Coefficient-only faces contribute zero
except for the exceptional +1 face. -/
theorem relator_demand {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    ∑ f : FaceId ds, (if rowHasStable f then
      (∑ i : Slot f, demand h (start (exceptionRow ds)) ⟨f,i⟩) else 0) =
        (-1 : ZMod 5) := by
  classical
  let root := start (exceptionRow ds)
  let s (f : FaceId ds) : ZMod 5 := ∑ i : Slot f, demand h root ⟨f,i⟩
  have total : (∑ f : FaceId ds, s f) = 0 := by
    simpa only [s,Fintype.sum_sigma] using demand_zero h root
  have other : (∑ f : FaceId ds, if rowHasStable f then 0 else s f) = 1 := by
    rw [Finset.sum_eq_single (exceptionRow ds)]
    · simp [s,root,exception_has_no_stable,demand_empty_row,Relation.EqvGen.refl,
        exception_read_inner,wordResidue,residue,c]
    · intro f _ neq
      by_cases hf : rowHasStable f
      · simp [hf]
      · simp [hf,s,demand_empty_row,unhit_row_zero f neq (fun i v => hf ⟨i,v⟩)]
    · simp
  have split : (∑ f : FaceId ds, s f) =
      (∑ f : FaceId ds, if rowHasStable f then s f else 0) +
      (∑ f : FaceId ds, if rowHasStable f then 0 else s f) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : rowHasStable f <;> simp [hf]
  rw [total,other] at split
  exact add_eq_zero_iff_eq_neg.mp split.symm

#print axioms demand_zero
#print axioms relator_demand
end AK3.SSeven.FreeCap.Anchored
