import LiveBoundary

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery CoeffErasure
open Anchored (stable rowWord exceptionRow exception_read_inner unhit_row_zero row_residue_sum)
open Seam (rowHasStable exception_has_no_stable)
open SeamBoundary (literalUnit)
open scoped BigOperators Classical

variable {ds : List Cell} {p : Perm (Augmented ds)} {es : BandList ds} {live : FaceId ds → Prop}

theorem power_row (i : Place ds) (n : Nat) :
    i.1=((faceForward ds ^ n) i).1 :=
  (same_face _ _).mp ⟨n,by rw [zpow_natCast]⟩

theorem coeff_interval (s : Live ds p es live) (i : Place ds) (li : live i.1)
    (n : Nat) (non : ∀ k<n, ¬stable ((faceForward ds ^ k) i)) :
    tag p es i=tag p es ((faceForward ds ^ n) i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    exact (ih (fun k hk => non k (by omega))).trans
      (coefficient_along s _ (power_row i n ▸ li) (non n (by omega)))

noncomputable def raw (p : Perm (Augmented ds)) (es : BandList ds)
    (live : FaceId ds → Prop) (r : region p es) (i : Place ds) : ZMod 5 :=
  if live i.1 ∧ ¬stable i ∧ tag p es i=r then residue (Anchored.read i) else 0

noncomputable def rawAug (p : Perm (Augmented ds)) (es : BandList ds)
    (live : FaceId ds → Prop) (r : region p es) : Augmented ds → ZMod 5
  | .inl _ => 0
  | .inr i => raw p es live r i

theorem raw_aug_anti (s : Live ds p es live) (r : region p es) (d : Augmented ds) :
    rawAug p es live r (bandPerm es d) = -rawAug p es live r d := by
  cases d with
  | inl x => rw [unused_band _ _ (s.noAux x)]; simp [rawAug]
  | inr i =>
    by_cases li : live i.1
    · obtain ⟨j,mj,lj,sg⟩ := mate_exists s i li
      rw [mj]
      change raw p es live r j = -raw p es live r i
      have st : stable j ↔ stable i := by simp only [stable,sg,reflected]
      by_cases si : stable i
      · simp [raw,si,st.mpr si]
      · have eq := coefficient_mate s i li si mj
        have sj := mt st.mp si
        have neg : residue (Anchored.read j) = -residue (Anchored.read i) := by
          rw [sg]
          cases hp : (Anchored.read i).2 <;> simp [reflected,residue,hp]
        by_cases rr : tag p es i=r
        · simp [raw,li,lj,si,sj,←eq,rr,neg]
        · simp [raw,li,lj,si,sj,←eq,rr]
    · rw [unused_band _ _ (mt (s.inner i).mp li)]
      simp [rawAug,raw,li]

theorem total_raw (s : Live ds p es live) (r : region p es) :
    (∑ i : Place ds, raw p es live r i)=0 := by
  let z : ZMod 5 := ∑ d : Augmented ds, rawAug p es live r d
  have e : z = -z := calc
    _ = ∑ d : Augmented ds, rawAug p es live r (bandPerm es d) :=
      (Fintype.sum_equiv (bandPerm es) _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [raw_aug_anti s,Finset.sum_neg_distrib,z]
  have twice : (2 : ZMod 5)*z=0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr e
  have zz : z=0 := calc
    z = ((3 : ZMod 5)*2)*z := by rw [show (3 : ZMod 5)*2=1 by decide,one_mul]
    _ = 0 := by rw [mul_assoc,twice,mul_zero]
  simpa [z,Fintype.sum_sum_type,rawAug,Augmented] using zz

theorem empty_raw_row (s : Live ds p es live) (r : region p es)
    (f : FaceId ds) (no : ¬rowHasStable f) :
    (∑ i : Slot f, raw p es live r ⟨f,i⟩) =
      if live f ∧ tag p es (start f)=r then wordResidue (rowWord f) else 0 := by
  have non (i : Slot f) : ¬stable (⟨f,i⟩ : Place ds) := fun v => no ⟨i,v⟩
  by_cases lf : live f
  · have same (i : Slot f) : tag p es ⟨f,i⟩=tag p es (start f) := by
      obtain ⟨n,_,hn⟩ := ((same_face (⟨f,i⟩ : Place ds) (start f)).mpr rfl).exists_pow_eq'
      rw [←hn]
      apply coeff_interval s _ lf
      intro k _
      have hr := power_row (⟨f,i⟩ : Place ds) k
      generalize (faceForward ds ^ k) (⟨f,i⟩ : Place ds)=j at hr ⊢
      rcases j with ⟨g,a⟩
      change f=g at hr
      subst g
      exact non a
    by_cases rr : tag p es (start f)=r
    · simp [raw,lf,non,same,rr,row_residue_sum]
    · simp [raw,lf,non,same,rr]
  · simp [raw,lf]

noncomputable def liveUnit (live : FaceId ds → Prop) (i : Place ds) : ZMod 5 :=
  if live i.1 then literalUnit i else 0

set_option maxHeartbeats 600000 in
theorem live_region_balance (s : Live ds p es live) (r : region p es) :
    (∑ i : Place ds, if tag p es i=r then liveUnit live i else 0) =
      if r=tag p es (start (exceptionRow ds)) then (-1 : ZMod 5) else 0 := by
  let f (a : FaceId ds) : ZMod 5 := ∑ i : Slot a, raw p es live r ⟨a,i⟩
  have z : (∑ a : FaceId ds, f a)=0 := by
    simpa only [f,Fintype.sum_sigma] using total_raw s r
  have o : (∑ a : FaceId ds, if rowHasStable a then 0 else f a)=
      if r=tag p es (start (exceptionRow ds)) then (1 : ZMod 5) else 0 := by
    rw [Finset.sum_eq_single (exceptionRow ds)]
    · simp [f,exception_has_no_stable,empty_raw_row s r,s.exception,
        exception_read_inner,wordResidue,residue,c,eq_comm]
    · intro a _ ne
      by_cases h : rowHasStable a
      · simp [h]
      · simp [h,f,empty_raw_row s r a h,unhit_row_zero a ne (fun i v => h ⟨i,v⟩)]
    · simp
  have sum : (∑ i : Place ds, if tag p es i=r then liveUnit live i else 0) =
      ∑ a : FaceId ds, if rowHasStable a then f a else 0 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : rowHasStable a
    · simp only [ite_eq_left h,f]
      apply Finset.sum_congr rfl
      intro i _
      by_cases la : live a <;> by_cases ts : stable (⟨a,i⟩ : Place ds) <;>
        by_cases rr : tag p es (⟨a,i⟩ : Place ds)=r <;> simp [liveUnit,literalUnit,raw,ts,rr,h,la]
    · simp [h,liveUnit,literalUnit]
  have split : (∑ a : FaceId ds, f a)=
      (∑ a : FaceId ds, if rowHasStable a then f a else 0) +
        (∑ a : FaceId ds, if rowHasStable a then 0 else f a) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : rowHasStable a <;> simp [h]
  rw [z,←sum,o] at split
  by_cases mr : r=tag p es (start (exceptionRow ds))
  · simp only [ite_eq_left mr] at split ⊢
    exact add_eq_zero_iff_eq_neg.mp split.symm
  · simp [mr] at split ⊢
    exact split.symm

#print axioms total_raw
#print axioms live_region_balance
end AK3.SSeven.FreeCap.LiveBoundary
