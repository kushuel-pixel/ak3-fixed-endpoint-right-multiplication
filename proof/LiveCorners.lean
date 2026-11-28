import LiveSelect

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam 
open Anchored (stable)
open scoped Classical BigOperators

variable {ds : List Cell} {p : Perm (Augmented ds)} {es : BandList ds} {live : FaceId ds → Prop}

abbrev LiveStable (live : FaceId ds → Prop) := {i : Place ds // live i.1 ∧ stable i}

theorem hit_forward (i : Place ds) (h : rowHasStable i.1) :
    ∃ n : Nat, stable ((faceForward ds ^ n) i) := by
  obtain ⟨q,st⟩ := h
  obtain ⟨m,_,hm⟩ := ((same_face i (⟨i.1,q⟩ : Place ds)).mpr rfl).exists_pow_eq'
  exact ⟨m,hm.symm ▸ st⟩

noncomputable def firstCorner (live : FaceId ds → Prop) (i : Place ds) :
    Option (LiveStable live) :=
  if h : live i.1 ∧ ¬stable i ∧ rowHasStable i.1 then
    let n := Nat.find (hit_forward i h.2.2)
    some ⟨(faceForward ds ^ n) i,power_row i _ ▸ h.1,Nat.find_spec (hit_forward i h.2.2)⟩
  else none

theorem no_corner_zero (i : Place ds) (hn : firstCorner live i=none) :
    liveUnit live i=0 := by
  by_cases h : live i.1 ∧ ¬stable i ∧ rowHasStable i.1
  · simp [firstCorner,h] at hn
  · by_cases li : live i.1
    · have h' : ¬(¬stable i ∧ rowHasStable i.1) := fun t => h ⟨li,t⟩
      simp [liveUnit,SeamBoundary.literalUnit,li,h']
    · simp [liveUnit,li]

theorem first_corner_rim (s : Live ds p es live) (i : Place ds) (q : LiveStable live)
    (eq : firstCorner live i=some q) : rimAt p es i=rimAt p es q.val := by
  by_cases h : live i.1 ∧ ¬stable i ∧ rowHasStable i.1
  · let ex := hit_forward i h.2.2
    have ord (k : Nat) (hk : k < Nat.find ex) : ¬stable ((faceForward ds ^ k) i) :=
      fun v => (Nat.not_le_of_lt hk) (Nat.find_min' ex v)
    have e : (faceForward ds ^ Nat.find ex) i=q.val := by
      have z := Option.some.inj (by simpa only [firstCorner,dite_eq_left h] using eq :
        some (⟨(faceForward ds ^ Nat.find ex) i,power_row i _ ▸ h.1,
          Nat.find_spec ex⟩ : LiveStable live)=some q)
      exact congrArg Subtype.val z
    exact (rim_along s i h.1 _ ord).trans (congrArg (rimAt p es) e)
  · simp [firstCorner,h] at eq

noncomputable def cornerWeight (live : FaceId ds → Prop) (q : LiveStable live) : ZMod 5 :=
  ∑ i : Place ds, if firstCorner live i=some q then liveUnit live i else 0

theorem live_rim_is_literal_corners (s : Live ds p es live)
    [Fintype (LiveStable live)] (b : Rim p es) :
    (∑ q : LiveStable live, if rimAt p es q.val=b then cornerWeight live q else 0)
      = rimWeight p es live b := by
  unfold cornerWeight rimWeight
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases e : firstCorner live i with
  | none => simp [no_corner_zero i e]
  | some q =>
    rw [Finset.sum_eq_single q]
    · rw [first_corner_rim s i q e]
      simp
    · intro a _ ne
      simp [ne.symm]
    · simp

#print axioms live_rim_is_literal_corners
end AK3.SSeven.FreeCap.LiveBoundary
