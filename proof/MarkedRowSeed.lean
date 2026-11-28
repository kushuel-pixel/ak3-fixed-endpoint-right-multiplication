import MinimumReduced

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule
open LiteralMirror
open Anchored (stable rowWord)

def rowMark {ds : List Cell} (f : FaceId ds) : Option (Sheet × Bool) :=
  if h : f.val<ds.length then ds[f.val].kind.map (fun i => (i,ds[f.val].sign)) else none

theorem rowMark_exact {ds : List Cell} (f : FaceId ds) (i : Sheet) (s : Bool)
    (eq : rowMark f=some (i,s)) : rowWord f=faceWord i s := by
  rw [Anchored.row_word]
  unfold rowMark at eq
  split at eq <;> rename_i hi
  · rw [dite_eq_left hi]
    cases k : ds[f.val].kind with
    | none => simp [k] at eq
    | some j =>
      have e : j=i ∧ ds[f.val].sign=s := by simpa [k] using eq
      rw [←e.1,←e.2]
      cases hs : ds[f.val].sign <;> simp [signed,k,faceWord,hs,FreeGroup.invRev_invRev]
  · simp at eq

theorem stable_row_marked {ds : List Cell} (f : FaceId ds) (u : Slot f)
    (st : stable ⟨f,u⟩) : ∃ i s, rowMark f=some (i,s) := by
  by_contra! no
  have row : rowWord f = [c] ∨ rowWord f=face none ∨ rowWord f=FreeGroup.invRev (face none) := by
    rw [Anchored.row_word]
    split <;> rename_i h
    · have k : ds[f.val].kind=none := by
        cases e : ds[f.val].kind with
        | none => rfl
        | some i => exact False.elim (no i ds[f.val].sign (by simp [rowMark,h,e]))
      cases hs : ds[f.val].sign
      · exact .inr (.inl (by simp [signed,k,hs,FreeGroup.invRev_invRev]))
      · exact .inr (.inr (by simp [signed,k,hs]))
    · exact .inl rfl
  have weak (w : Word) (l : w=[c] ∨ w=face none ∨ w=FreeGroup.invRev (face none)) :
      ∀ a∈w, (a : Letter).1≠1 := by
    rcases l with rfl|rfl|rfl <;> decide +kernel
  apply weak _ row (Anchored.read ⟨f,u⟩) _ st
  rw [Anchored.slot_read]
  exact List.getElem_mem _

/-- No label matching is outsourced: both endpoints of a live stable
edge are actually surviving stable slots on signed literal relators. -/
theorem live_marked_partner {ds : List Cell} {p : Perm (Augmented ds)}
    {es : BandList ds} {live : FaceId ds → Prop}
    (h : Live ds p es live) (j : Place ds) (lj : live j.1) (st : stable j) :
    ∃ (q : Place ds) (i k : Sheet) (s v : Bool),
      bandPerm es (.inr j)=.inr q ∧ live q.1 ∧ stable q ∧
      rowMark j.1=some (i,s) ∧ rowMark q.1=some (k,v) ∧
      rowWord j.1=faceWord i s ∧ rowWord q.1=faceWord k v := by
  obtain ⟨q,m,lq,sg⟩ := mate_exists h j lj
  have sq : stable q := by simpa only [stable,sg,reflected] using st
  obtain ⟨i,s,mi⟩ := stable_row_marked j.1 j.2 st
  obtain ⟨k,v,mk⟩ := stable_row_marked q.1 q.2 sq
  exact ⟨q,i,k,s,v,m,lq,sq,mi,mk,rowMark_exact _ _ _ mi,rowMark_exact _ _ _ mk⟩

#print axioms rowMark_exact
#print axioms stable_row_marked
#print axioms live_marked_partner
end AK3.SSeven.FreeCap.LiveBoundary
