import PhysicalClock

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold CoeffErasure Surgery BandOverlay Seam CapSchedule ScaffoldBands

abbrev leftTail {ds : List Cell} (f : FaceId ds) (u : Slot f) :=
  afterCut (clock f) u.val

abbrev rightTail {ds : List Cell} (f g : FaceId ds) (u : Slot f) :=
  afterCut (clock g) (reverseSlot f g u).val

def literalPairs {ds : List Cell} (f g : FaceId ds) (u : Slot f) :
    List (Augmented ds×Augmented ds) :=
  (rightTail f g u).reverse.zip (leftTail f u)

theorem mirror_offset {ds : List Cell} (f g : FaceId ds)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f)) (u : Slot f) :
    (reverseSlot f g u).val=indexBack (Anchored.rowWord f) u.val := by
  have dst : ((Blocks ds)[g.val]).length=(Anchored.rowWord f).length := by
    rw [←width g,opp,FreeGroup.invRev_length]
  have hi : u.val<(Anchored.rowWord f).length := by rw [width]; exact u.isLt
  unfold reverseSlot atSlot
  change indexBack (Anchored.rowWord f) u.val % ((Blocks ds)[g.val]).length = _
  rw [dst]
  apply Nat.mod_eq_of_lt
  unfold indexBack
  omega

theorem signed_tail_match {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f)) :
    (rightTail f g u).map (exactLabel ds) =
      FreeGroup.invRev ((leftTail f u).map (exactLabel ds)) := by
  rw [cut_read,cut_read,mirror_offset f g opp,opp]
  exact cut_inv _ (by rw [width]; exact u.isLt)

theorem length_of_tails {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f)) :
    (rightTail f g u).length=(leftTail f u).length := by
  have h := congrArg List.length (signed_tail_match f g u opp)
  simpa using h

theorem literal_columns {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f)) :
    (literalPairs f g u).map Prod.snd=leftTail f u ∧
    ((literalPairs f g u).map Prod.fst).reverse=rightTail f g u := by
  have len := length_of_tails f g u opp
  refine ⟨?_,?_⟩
  · unfold literalPairs
    rw [List.map_snd_zip (by simp [len])]
  · unfold literalPairs
    rw [List.map_fst_zip (by simp [len]),List.reverse_reverse]

private theorem zip_letters {D : Type} (lab : D → Letter) (l r : List D)
    (e : l.map lab=(r.map lab).map reflected) :
    ∀ p∈l.zip r, lab p.2=reflected (lab p.1) := by
  induction l generalizing r with
  | nil => simp
  | cons a t ih =>
    cases r with
    | nil => simp
    | cons b u =>
      simp only [List.map_cons,List.cons.injEq] at e
      intro q h
      rcases List.mem_cons.mp h with rfl|hq
      · rw [e.1,reflected_twice]
      · exact ih u e.2 _ hq

/-- All side labels, including all unit coefficient sides, are
paired oppositely across the two exact cyclic cuts. -/
theorem literal_pairs_signed {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f)) :
    ∀ e∈literalPairs f g u, exactLabel ds e.2=reflected (exactLabel ds e.1) := by
  apply zip_letters
  rw [List.map_reverse,signed_tail_match f g u opp]
  simp [FreeGroup.invRev,reflected]

theorem used_columns {D : Type} (tr : List (D×D)) :
    (used tr).Perm (tr.map Prod.fst++tr.map Prod.snd) := by
  induction tr with
  | nil => exact .nil
  | cons q tr ih =>
    obtain ⟨a,b⟩ := q
    exact ((ih.cons b).trans List.perm_middle.symm).cons a

#print axioms literal_columns
#print axioms literal_pairs_signed
end AK3.SSeven.FreeCap.LiteralMirror
