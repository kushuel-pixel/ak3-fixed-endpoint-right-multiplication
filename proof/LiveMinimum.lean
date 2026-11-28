import LiveInitial

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam ComponentCensus Surgery
open Anchored (stable)
open SeamBoundary (retained)
open scoped Classical

noncomputable def liveRows {ds : List Cell} (live : FaceId ds → Prop) : Finset (FaceId ds) :=
  Finset.univ.filter live

theorem mem_liveRows {ds : List Cell} (live : FaceId ds → Prop) (a : FaceId ds) :
    a∈liveRows live ↔ live a := by
  classical
  simp [liveRows]

noncomputable def liveCount {ds : List Cell} (live : FaceId ds → Prop) : Nat :=
  (liveRows live).card

theorem live_count_drop {ds : List Cell} {live : FaceId ds → Prop} {f g : FaceId ds}
    (lf : live f) :
    liveCount (fun a => live a ∧ keepRows f g a) < liveCount live := by
  classical
  unfold liveCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro a h
    exact (mem_liveRows live a).mpr ((mem_liveRows _ a).mp h).1
  · intro eq
    have h : f ∈ liveRows (fun a => live a ∧ keepRows f g a) := by
      rw [eq]
      exact (mem_liveRows live f).mpr lf
    exact ((mem_liveRows _ f).mp h).2.1 rfl

def IsMinimum {ds : List Cell} (live : FaceId ds → Prop) : Prop :=
  ∀ (p : Perm (Augmented ds)) (es : BandList ds) (r : FaceId ds → Prop),
    Live ds p es r → liveCount live ≤ liveCount r

theorem least_live {ds : List Cell}
    (startExists : ∃ p es r, Live ds p es r) :
    ∃ p es r, Live ds p es r ∧ IsMinimum r := by
  classical
  let P (n : Nat) := ∃ (p : Perm (Augmented ds)) (es : BandList ds)
    (r : FaceId ds → Prop), Live ds p es r ∧ liveCount r=n
  obtain ⟨p,es,r,hr⟩ := startExists
  have ex : ∃ n, P n := ⟨liveCount r,p,es,r,hr,rfl⟩
  obtain ⟨q,ed,h,hv,w⟩ := Nat.find_spec ex
  refine ⟨q,ed,h,hv,?_⟩
  intro t et i hi
  rw [w]
  exact Nat.find_min' ex ⟨t,et,i,hi,rfl⟩

theorem minimum_literal_component (hy : yQ=1) :
    ∃ (ds : List Cell) (p : Perm (Augmented ds)) (es : BandList ds) (live : FaceId ds → Prop)
      (k : Solid p es) (b : Rim p es),
      Live ds p es live ∧ IsMinimum live ∧
      fTag p (retained ds es) b=k ∧ cornerSum live b≠0 ∧
      (∀ j : Rim p es, fTag p (retained ds es) j=k → j≠b → cornerSum live j=0) ∧
      pieceGap p (retained ds es) k=0 ∧
      ∃ j : Place ds, live j.1 ∧ stable j ∧ rimAt p es j=b := by
  obtain ⟨ds,es,history,s⟩ := exact_seam_planar hy
  have sg := scheduled_signed history (stage_initial ds) (signed_base ds)
  obtain ⟨p,out,live,hl,min⟩ := least_live ⟨duel ds,es,_,live_of_stage s sg⟩
  obtain ⟨k,b,h,nz,other,planar,port⟩ := select_live hl
  refine ⟨ds,p,out,live,k,b,hl,min,h,?_,?_,planar,port⟩
  · simpa only [cornerSum_eq hl b] using nz
  · intro j jt jne
    simpa only [cornerSum_eq hl j] using other j jt jne

#print axioms live_count_drop
#print axioms minimum_literal_component
end AK3.SSeven.FreeCap.LiveBoundary
