import OffsetPair

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule ScaffoldBands Dipole BandDeletion Switch SlotPrune

abbrev sideF {ds : List Cell} (f : FaceId ds) (u : Slot f) : Augmented ds := .inr ⟨f,u⟩
abbrev sideG {ds : List Cell} (f g : FaceId ds) (u : Slot f) : Augmented ds :=
  .inr ⟨g,reverseSlot f g u⟩

theorem cut_in_clock {ds : List Cell} (f : FaceId ds) (u : Slot f) {d : Augmented ds}
    (m : d∈afterCut (clock f) u.val++[sideF f u]) : d∈clock f := by
  rw [clock_cut] at m
  exact (List.rotate_perm (clock f) (u.val+1)).mem_iff.mp m

theorem literal_shape_nd {ds : List Cell} (f g : FaceId ds) (u : Slot f) (ng : f≠g) :
    (leftTail f u++[sideF f u]++rightTail f g u++[sideG f g u]).Nodup := by
  rw [List.append_assoc _ _ [sideG f g u]]
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  · rw [clock_cut]
    exact (List.rotate_perm _ _).nodup_iff.mpr (clock_nd f)
  · rw [clock_cut]
    exact (List.rotate_perm _ _).nodup_iff.mpr (clock_nd g)
  · intro d one e two eq
    exact clock_disjoint ng d (cut_in_clock f u one)
      (eq.symm ▸ cut_in_clock g (reverseSlot f g u) two)

theorem literal_tasks_nd {ds : List Cell} (f g : FaceId ds) (u : Slot f) (ng : f≠g)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f)) :
    (used (literalPairs f g u)).Nodup := by
  obtain ⟨ls,rs⟩ := literal_columns f g u opp
  have n := literal_shape_nd f g u ng
  rw [List.append_assoc _ _ [sideG f g u]] at n
  have left := (List.nodup_append.mp ((List.nodup_append.mp n).1)).1
  have right := (List.nodup_append.mp ((List.nodup_append.mp n).2.1)).1
  apply (used_columns _).nodup_iff.mpr
  rw [ls,←List.reverse_reverse ((literalPairs f g u).map Prod.fst),rs]
  refine List.nodup_append.mpr ⟨by simpa only [List.nodup_reverse] using right,left,?_⟩
  intro a h b k eq
  simp only [List.mem_reverse] at h
  exact clock_disjoint (Ne.symm ng) a
    (cut_in_clock g _ (List.mem_append_left _ h))
    (eq.symm ▸ cut_in_clock f _ (List.mem_append_left _ k))

theorem literal_not_common {ds : List Cell} (f g : FaceId ds) (u : Slot f) (ng : f≠g)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (d : Augmented ds) (m : d∈used (literalPairs f g u)) :
    d≠sideF f u ∧ d≠sideG f g u ∧ ∃ i : Place ds, d=.inr i := by
  obtain ⟨ls,rs⟩ := literal_columns f g u opp
  rw [(used_columns _).mem_iff,ls,←List.reverse_reverse ((literalPairs f g u).map Prod.fst),rs] at m
  simp only [List.mem_append,List.mem_reverse] at m
  have n := literal_shape_nd f g u ng
  rw [List.append_assoc _ _ [sideG f g u]] at n
  have noL (x : Augmented ds) (h : x∈leftTail f u) : x≠sideF f u ∧ x≠sideG f g u := by
    refine ⟨?_,?_⟩
    · intro eq
      exact (List.nodup_append.mp (List.nodup_append.mp n).1).2.2 _
        h _ (by simp) eq
    · intro eq
      exact (List.nodup_append.mp n).2.2 _ (List.mem_append_left _ h) _ (by simp) eq
  have noR (x : Augmented ds) (h : x∈rightTail f g u) : x≠sideF f u ∧ x≠sideG f g u := by
    refine ⟨?_,?_⟩
    · intro eq
      exact (List.nodup_append.mp n).2.2 _ (by simp) _
        (List.mem_append_left _ h) eq.symm
    · intro eq
      exact (List.nodup_append.mp (List.nodup_append.mp n).2.1).2.2 _
        h _ (by simp) eq
  rcases m with m|m
  · obtain ⟨j,eq⟩ := (clock_mem g d).mp (cut_in_clock g _ (List.mem_append_left _ m))
    exact ⟨(noR d m).1,(noR d m).2,_,eq⟩
  · obtain ⟨j,eq⟩ := (clock_mem f d).mp (cut_in_clock f _ (List.mem_append_left _ m))
    exact ⟨(noL d m).1,(noL d m).2,_,eq⟩

noncomputable def afterCoeff (ds : List Cell) (d : Augmented ds) : ZMod 5 := by
  classical
  exact match d with
  | .inl _ => 0
  | .inr i => if Anchored.stable i then afterMass i.1 i.2 else 0

noncomputable def beforeCoeff (ds : List Cell) (d : Augmented ds) : ZMod 5 := by
  classical
  exact match d with
  | .inl _ => 0
  | .inr i => if Anchored.stable i then beforeMass i.1 i.2 else 0

theorem literal_tasks_corners {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (i : Sheet) (s : Bool) (hf : Anchored.rowWord f=faceWord i s)
    (hg : Anchored.rowWord g=faceWord i (!s)) :
    ∀ e∈literalPairs f g u, beforeCoeff ds e.2 = -afterCoeff ds e.1 := by
  classical
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  intro e em
  obtain ⟨v,rfl⟩ := paired_at_reverse_slot f g u opp e em
  by_cases st : Anchored.stable ⟨f,v⟩
  · obtain ⟨_,rv,_,mir⟩ := actual_mirror_corners f g i s hf hg v st
    simpa [beforeCoeff,afterCoeff,st,rv] using mir
  · have mr := literal_pairs_signed f g u opp _ em
    have ns : ¬ Anchored.stable ⟨g,reverseSlot f g v⟩ := by
      intro h
      apply st
      change (Anchored.read ⟨f,v⟩).1=1
      have e := congrArg Prod.fst mr
      change (Anchored.read ⟨f,v⟩).1=(Anchored.read ⟨g,reverseSlot f g v⟩).1 at e
      exact e.trans h
    simp [afterCoeff,beforeCoeff,st,ns]

#print axioms literal_tasks_nd
#print axioms literal_tasks_corners
end AK3.SSeven.FreeCap.LiteralMirror
