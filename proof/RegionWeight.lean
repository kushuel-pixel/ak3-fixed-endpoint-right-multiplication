import RegionGluing

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam CoeffErasure
open Anchored (stable rowWord exceptionRow exception_read_inner unhit_row_zero row_residue_sum)
open scoped BigOperators

abbrev tag {ds : List Cell} (es : BandList ds) (i : Place ds) : Region ds es := regionOf ds es (.inr i)

abbrev marked {ds : List Cell} (es : BandList ds) : Region ds es :=
  tag es (start (exceptionRow ds))

noncomputable def rawWeight {ds : List Cell} (es : BandList ds) (r : Region ds es)
    (i : Place ds) : ZMod 5 := by
  classical
  exact if ¬ stable i ∧ tag es i=r then residue (Anchored.read i) else 0

theorem raw_anti {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (r : Region ds es) (i : Place ds) :
    rawWeight es r ((fromStage s sg).mate i) = -rawWeight es r i := by
  classical
  by_cases st : stable i
  · simp [rawWeight,st,(mate_keeps_stable (fromStage s sg) i).mpr st]
  · have sn : ¬stable ((fromStage s sg).mate i) :=
      fun e => st ((mate_keeps_stable (fromStage s sg) i).mp e)
    have e := coefficient_pair s sg i st
    change tag es i = tag es ((fromStage s sg).mate i) at e
    by_cases hh : tag es i=r <;> simp [rawWeight,st,sn,←e,hh,mate_residue]

theorem total_raw_zero {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es) (r : Region ds es) :
    (∑ i : Place ds, rawWeight es r i)=0 := by
  let z : ZMod 5 := ∑ i : Place ds, rawWeight es r i
  have e : z = -z := calc
    _ = ∑ i : Place ds, rawWeight es r ((fromStage s sg).mate i) :=
      (Fintype.sum_equiv (fromStage s sg).mate _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [raw_anti s sg,Finset.sum_neg_distrib,z]
  have twice : (2 : ZMod 5)*z=0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr e
  change z=0
  calc
    z = ((3 : ZMod 5)*2)*z := by rw [show (3 : ZMod 5)*2=1 by decide,one_mul]
    _ = 0 := by rw [mul_assoc,twice,mul_zero]

open scoped Classical in
theorem empty_row_weight {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (r : Region ds es) (f : FaceId ds) (no : ¬ rowHasStable f) :
    (∑ i : Slot f, rawWeight es r ⟨f,i⟩) =
      if tag es (start f)=r then wordResidue (rowWord f) else 0 := by
  classical
  have same (i : Slot f) : tag es ⟨f,i⟩=tag es (start f) := by
    apply coefficient_region_forward s sg
    exact Seam.unhit_face_one_region (fromStage s sg) ⟨f,i⟩ (start f) rfl (fun j v => no ⟨j,v⟩)
  by_cases hr : tag es (start f)=r
  · simp [rawWeight,same,hr,(show ∀ i : Slot f, ¬stable ⟨f,i⟩ from fun i v => no ⟨i,v⟩),
      row_residue_sum]
  · simp [rawWeight,same,hr]

noncomputable def literalUnit {ds : List Cell} (i : Place ds) : ZMod 5 := by
  classical
  exact if ¬stable i ∧ rowHasStable i.1 then residue (Anchored.read i) else 0

open scoped Classical in
theorem region_balance {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es) (r : Region ds es) :
    (∑ i : Place ds, if tag es i=r then literalUnit i else 0) =
      if r=marked es then (-1 : ZMod 5) else 0 := by
  classical
  let f (a : FaceId ds) : ZMod 5 := ∑ i : Slot a, rawWeight es r ⟨a,i⟩
  have z : (∑ a : FaceId ds, f a)=0 := by
    simpa only [f,Fintype.sum_sigma] using total_raw_zero s sg r
  have o : (∑ a : FaceId ds, if rowHasStable a then 0 else f a)=
      if r=marked es then (1 : ZMod 5) else 0 := by
    rw [Finset.sum_eq_single (exceptionRow ds)]
    · simp [f,exception_has_no_stable,empty_row_weight s sg r,
        exception_read_inner,wordResidue,residue,c,eq_comm]
    · intro a _ ne
      by_cases h : rowHasStable a
      · simp [h]
      · simp [h,f,empty_row_weight s sg r a h,unhit_row_zero a ne (fun i v => h ⟨i,v⟩)]
    · simp
  have sum : (∑ i : Place ds, if tag es i=r then literalUnit i else 0) =
      ∑ a : FaceId ds, if rowHasStable a then f a else 0 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : rowHasStable a
    · simp only [ite_eq_left h,f]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ts : stable (⟨a,i⟩ : Place ds) <;>
        by_cases rr : tag es (⟨a,i⟩ : Place ds)=r <;> simp [literalUnit,rawWeight,ts,rr,h]
    · simp [h,literalUnit]
  have split : (∑ a : FaceId ds, f a)=
      (∑ a : FaceId ds, if rowHasStable a then f a else 0) +
        (∑ a : FaceId ds, if rowHasStable a then 0 else f a) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : rowHasStable a <;> simp [h]
  rw [z,←sum,o] at split
  by_cases mr : r=marked es
  · simp only [ite_eq_left mr] at split ⊢
    exact add_eq_zero_iff_eq_neg.mp split.symm
  · simp [mr] at split ⊢
    exact split.symm

#print axioms region_balance
end AK3.SSeven.FreeCap.SeamBoundary
