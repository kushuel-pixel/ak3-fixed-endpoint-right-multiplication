import MarkedRowSeed

namespace AK3.SSeven.FreeCap.LiveBoundary
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule
open LiteralMirror
open Anchored (rowWord)

def rawUnsigned (n j : Nat) (s : Bool) : Nat :=
  if s then n-1-j else j

theorem raw_marks_force_reflection {ds : List Cell} {f g : FaceId ds}
    (u : Slot f) (v : Slot g) (i : Sheet) (s : Bool)
    (mf : rowMark f=some (i,s)) (mg : rowMark g=some (i,!s))
    (mark : rawUnsigned (rowWord f).length u.val s =
      rawUnsigned (rowWord g).length v.val (!s)) :
    v=reverseSlot f g u := by
  have hf := rowMark_exact f i s mf
  have hg := rowMark_exact g i (!s) mg
  have lens : (rowWord g).length=(rowWord f).length := by
    rw [hg,hf,switch_face]
    simp [FreeGroup.invRev]
  have hu : u.val<(rowWord f).length := by rw [width]; exact u.isLt
  have hv : v.val<(rowWord g).length := by rw [width]; exact v.isLt
  have reflectedIndex : v.val=indexBack (rowWord f) u.val := by
    unfold indexBack
    rw [lens] at hv mark
    cases s <;> simp [rawUnsigned] at mark <;> omega
  rw [reverseSlot,←reflectedIndex,physical_slot]

/-- Same sheet, unsigned raw side index, and opposite orientation cannot
occur at paired live sides of the minimum diagram. This uses raw side
indices, prior to conversion to the curvature chart's corner indices. -/
theorem raw_mark_separation {ds : List Cell}
    {es : BandList ds} {live : FaceId ds → Prop}
    (min : NoLiteralDipole es live)
    (f g : FaceId ds) (u : Slot f) (v : Slot g) (i : Sheet) (s : Bool)
    (lf : live f) (lg : live g)
    (mf : rowMark f=some (i,s)) (mg : rowMark g=some (i,!s))
    (mark : rawUnsigned (rowWord f).length u.val s =
      rawUnsigned (rowWord g).length v.val (!s)) :
    bandPerm es (.inr ⟨f,u⟩)≠.inr ⟨g,v⟩ := by
  have eq := raw_marks_force_reflection u v i s mf mg mark
  subst v
  exact min f g u i s lf lg (rowMark_exact f i s mf) (rowMark_exact g i (!s) mg)

#print axioms raw_marks_force_reflection
#print axioms raw_mark_separation
end AK3.SSeven.FreeCap.LiveBoundary
