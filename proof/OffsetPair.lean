import ActualRotation

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold CoeffErasure Surgery BandOverlay Seam

theorem tail_index {ds : List Cell} (f : FaceId ds) (u : Slot f) (j : Nat)
    (hj : j<(afterCut (clock f) u.val).length) :
    (afterCut (clock f) u.val)[j] = Sum.inr (⟨f,atSlot f (j+(u.val+1))⟩ : Place ds) := by
  unfold afterCut at *
  simp only [List.getElem_dropLast,List.getElem_rotate,clock_length]
  simp [clock,atSlot]

theorem mirror_mod (m u j : Nat) (hu : u<m) (hj : j<m-1) :
    ((m-1-(j+1))+(m-1-u+1))%m =
      m-1-((j+(u+1))%m) := by
  have huj : j+(u+1)<2*m := by omega
  by_cases cut : j+(u+1)<m
  · rw [Nat.mod_eq_of_lt cut,Nat.mod_eq_sub_mod (by omega : m≤m-1-(j+1)+(m-1-u+1)),
      Nat.mod_eq_of_lt (by omega : m-1-(j+1)+(m-1-u+1)-m<m)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : m-1-(j+1)+(m-1-u+1)<m),
      Nat.mod_eq_sub_mod (by omega : m≤j+(u+1)),Nat.mod_eq_of_lt (by omega : j+(u+1)-m<m)]
    omega

theorem paired_at_reverse_slot {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (e : Augmented ds×Augmented ds) (he : e∈literalPairs f g u) :
    ∃ w : Slot f, e=(.inr ⟨g,reverseSlot f g w⟩,.inr ⟨f,w⟩) := by
  let m := ((Blocks ds)[f.val]).length
  have equal : ((Blocks ds)[g.val]).length=m := by
    change ((Blocks ds)[g.val]).length=((Blocks ds)[f.val]).length
    rw [←width g,opp,FreeGroup.invRev_length,width f]
  have len : (rightTail f g u).length=m-1 := by
    simp [afterCut,equal]
  have len' : (leftTail f u).length=m-1 := by simp [afterCut,m]
  obtain ⟨j,hj,rev⟩ := List.mem_iff_getElem.mp he
  have h1 : j<(rightTail f g u).reverse.length := by simpa [literalPairs,len,len'] using hj
  have h2 : j<(leftTail f u).length := by simpa [literalPairs,len,len'] using hj
  have hmid : (rightTail f g u).length-1-j < (rightTail f g u).length := by
    have : j<(rightTail f g u).length := by simpa using h1
    omega
  let w := atSlot f (j+(u.val+1))
  have hw : (((rightTail f g u).reverse)[j]'h1) =
      (.inr (⟨g,reverseSlot f g w⟩ : Place ds)) := by
    rw [List.getElem_reverse,tail_index]
    apply congrArg Sum.inr
    apply congrArg (fun z : Slot g => (⟨g,z⟩ : Place ds))
    apply Fin.ext
    have hq := mirror_offset f g opp w
    have hu := mirror_offset f g opp u
    change ( (rightTail f g u).length - 1 - j + ((reverseSlot f g u).val + 1)) %
       ((Blocks ds)[g.val]).length = (reverseSlot f g w).val
    rw [hq,hu]
    unfold indexBack
    rw [width, len,equal]
    change ((m-1-1-j)+(m-1-u.val+1))%m = m-1-((j+(u.val+1))%m)
    have h : j<m-1 := len' ▸ h2
    have q := mirror_mod m u.val j u.isLt h
    rw [show m-1-1-j=m-1-(j+1) by omega]
    exact q
  have hr : ((leftTail f u)[j]'h2) = .inr (⟨f,w⟩ : Place ds) :=
    tail_index f u j h2
  refine ⟨w,?_⟩
  rw [←rev]
  have zbound : j < (((rightTail f g u).reverse).zip (leftTail f u)).length := hj
  exact (List.getElem_zip (h := zbound)).trans (Prod.ext hw hr)

#print axioms paired_at_reverse_slot
end AK3.SSeven.FreeCap.LiteralMirror
