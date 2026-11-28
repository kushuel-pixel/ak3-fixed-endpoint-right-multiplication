import ReductionLedgerSeed
import SingleBoundary

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery
open Anchored (stable exceptionRow)
open SeamBoundary (retained erased full partition_perm)
open ReducedPreparation (mate_keeps_used)

structure Live (ds : List Cell) (p : Perm (Augmented ds)) (es : BandList ds)
    (live : FaceId ds → Prop) : Prop where
  matching : (used es).Nodup
  planar : gap p es=0
  signed : Signed (exactLabel ds) es
  inner : ∀ i : Place ds, (Sum.inr i : Augmented ds)∈used es ↔ live i.1
  noAux : ∀ d : Surgery.Boundary ds × Bool, (Sum.inl d : Augmented ds)∉used es
  step : ∀ i : Place ds, live i.1 → p (.inr i)=.inr (faceForward ds i)
  exception : live (exceptionRow ds)

variable {ds : List Cell} {p : Perm (Augmented ds)} {es : BandList ds} {live : FaceId ds → Prop}

theorem split_nd (s : Live ds p es live) : (used (full ds es)).Nodup :=
  (used_perm (partition_perm ds es)).nodup_iff.mpr s.matching

theorem split_zero (s : Live ds p es live) : gap p (full ds es)=0 :=
  (gap_perm _ (partition_perm ds es) (split_nd s)).trans s.planar

abbrev region (p : Perm (Augmented ds)) (es : BandList ds) :=
  Components (faces p (full ds es)) (erased ds es)

abbrev tag (p : Perm (Augmented ds)) (es : BandList ds) (i : Place ds) : region p es :=
  cls (faces p (full ds es)) (erased ds es) (.inr i)

theorem mate_exists (s : Live ds p es live) (i : Place ds) (h : live i.1) :
    ∃ j : Place ds, bandPerm es (.inr i)=.inr j ∧ live j.1 ∧
      Anchored.read j=reflected (Anchored.read i) := by
  have u := (s.inner i).mpr h
  have m := mate_keeps_used s.matching u
  have sign := s.signed (.inr i) u
  generalize e : bandPerm es (.inr i)=d at m sign ⊢
  rcases d with aux|j
  · exact False.elim (s.noAux aux m)
  · exact ⟨j,rfl,(s.inner j).mp m,sign⟩

theorem coefficient_band (s : Live ds p es live) (i : Place ds)
    (h : live i.1) (u : ¬ stable i) :
    ∃ e ∈ erased ds es, (Sum.inr i : Augmented ds)=e.1 ∨ Sum.inr i=e.2 := by
  let x : Augmented ds := .inr i
  obtain ⟨⟨a,b⟩,e,alt⟩ := used_mem.mp ((s.inner i).mpr h)
  have sig : exactLabel ds b=reflected (exactLabel ds a) := by
    have r := s.signed a (used_mem.mpr ⟨(a,b),e,.inl rfl⟩)
    rwa [(partners es s.matching a b e).1] at r
  have no : ¬(exactLabel ds a).1=1 := by
    rcases alt with alt|alt
    · change x=a at alt
      rw [←alt]; exact u
    · change x=b at alt
      rw [show (exactLabel ds a).1=(exactLabel ds b).1 by rw [sig]; rfl,←alt]
      exact u
  exact ⟨(a,b),by simp [erased,SeamBoundary.stableBand,e,no],alt⟩

theorem coefficient_mate (s : Live ds p es live) (i : Place ds)
    (h : live i.1) (u : ¬stable i) {j : Place ds}
    (mj : bandPerm es (.inr i)=.inr j) : tag p es i=tag p es j := by
  obtain ⟨⟨a,b⟩,he,alt⟩ := coefficient_band s i h u
  have he' : (a,b)∈es := (List.mem_filter.mp he).1
  change tag p es i = cls (faces p (full ds es)) (erased ds es) (.inr j)
  unfold tag
  rw [←mj]
  rcases alt with e1|e1
  · change (Sum.inr i : Augmented ds)=a at e1
    rw [e1,(partners es s.matching a b he').1]
    exact cls_band _ _ he
  · change (Sum.inr i : Augmented ds)=b at e1
    rw [e1,(partners es s.matching a b he').2]
    exact (cls_band _ _ he).symm

theorem coefficient_along (s : Live ds p es live) (i : Place ds)
    (h : live i.1) (u : ¬stable i) : tag p es i=tag p es (faceForward ds i) := by
  obtain ⟨j,mj,_,_⟩ := mate_exists s i h
  have a := coefficient_mate s i h u mj
  have b := cls_rot (faces p (full ds es)) (erased ds es) (Sum.inr j)
  have ord : bandPerm (full ds es)=bandPerm es :=
    band_perm_order (partition_perm ds es) (split_nd s)
  have two := congrArg (fun q : Perm (Augmented ds) => q (.inr i))
    (matching_square s.matching)
  change bandPerm es (bandPerm es (.inr i)) = .inr i at two
  have e : faces p (full ds es) (.inr j)=.inr (faceForward ds i) := by
    unfold faces
    rw [Perm.mul_apply,ord,←mj,two,s.step i h]
  exact a.trans (b.trans (congrArg (cls (faces p (full ds es)) (erased ds es)) e))

#print axioms coefficient_mate
#print axioms coefficient_along
end AK3.SSeven.FreeCap.LiveBoundary
