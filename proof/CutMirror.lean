import RowMirror

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold CoeffErasure Surgery

def afterCut {A : Type} (l : List A) (j : Nat) := (l.rotate (j+1)).dropLast

theorem rotate_cut {A : Type} (l r : List A) (x : A) :
    (l++[x]++r).rotate (l.length+1)=r++l++[x] := by
  simpa [List.append_assoc] using List.rotate_append_length_eq (l++[x]) r

/-- Move the common side to the end of each cyclic row. The two
resulting tails are exactly inverse words, regardless of where
the common side was in the original linear spelling. -/
theorem cut_inv {w : Word} (j : Nat) (h : j<w.length) :
    afterCut (FreeGroup.invRev w) (indexBack w j) =
      FreeGroup.invRev (afterCut w j) := by
  let l := w.take j
  let r := w.drop (j+1)
  let x := w[j]
  have lw : l.length=j := List.length_take_of_le (by omega)
  have rw' : r.length=w.length-(j+1) := List.length_drop
  have split : l++[x]++r=w := by
    change w.take j ++ [w[j]] ++ w.drop (j+1)=w
    rw [←List.take_succ_eq_append_getElem h,List.take_append_drop]
  have first : w.rotate (j+1)=r++l++[x] := by
    rw [←lw,←split,rotate_cut]
  have minus : (FreeGroup.invRev r).length=indexBack w j := by
    simp only [FreeGroup.invRev_length,rw',indexBack]
    omega
  have inv : FreeGroup.invRev w = FreeGroup.invRev r++[reflected x]++FreeGroup.invRev l := by
    conv_lhs => rw [←split]
    simp only [FreeGroup.invRev_append]
    rw [List.append_assoc]
    rfl
  have other : (FreeGroup.invRev w).rotate (indexBack w j+1) =
      FreeGroup.invRev l++FreeGroup.invRev r++[reflected x] := by
    rw [←minus,inv,rotate_cut]
  unfold afterCut
  rw [first,other]
  simp [FreeGroup.invRev_append]

/-- Both end joins of the wrapped inverse tails are specified; the
common letter itself is at the final slot, not included in the tail. -/
theorem cut_last {A : Type} {w : List A} (j : Nat) (h : j<w.length) :
    afterCut w j++[w[j]]=w.rotate (j+1) := by
  let l := w.take j
  let r := w.drop (j+1)
  have lw : l.length=j := List.length_take_of_le (by omega)
  have cut : w.rotate (j+1)=r++l++[w[j]] := by
    have split : l++[w[j]]++r=w := by
      change w.take j ++ [w[j]] ++ w.drop (j+1)=w
      rw [←List.take_succ_eq_append_getElem h,List.take_append_drop]
    have ev := rotate_cut l r w[j]
    rw [split,lw] at ev
    exact ev
  unfold afterCut
  rw [cut]
  simp

#print axioms cut_inv
#print axioms cut_last
end AK3.SSeven.FreeCap.LiteralMirror
