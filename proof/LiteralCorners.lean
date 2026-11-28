import ActualException
import RelativeFaceSpelling

namespace AK3.SSeven.FreeCap.LiteralCorners
open CoeffErasure Scaffold

def positive (s : Syll) : Word := List.replicate s.2 c
def signedT (s : Syll) : Letter := (1,Relative.outgoingSign s)

def polygon (i : Sheet) : Word :=
  (relator i).flatMap (fun s => positive s ++ [signedT s])

def lead (i : Sheet) : Word := if i=3 then [t] else []

/-- The actual ordinary free-group positive face has the same cyclic
blocks as the relative polygon, with c expanded into unit letters. -/
theorem literal_polygon (i : Sheet) :
    face (some i) ++ lead i = lead i ++ polygon i := by
  fin_cases i <;> decide +kernel

theorem literal_inverse (i : Sheet) :
    FreeGroup.invRev (lead i) ++ FreeGroup.invRev (face (some i)) =
      FreeGroup.invRev (polygon i) ++ FreeGroup.invRev (lead i) := by
  have e := congrArg FreeGroup.invRev (literal_polygon i)
  simpa only [FreeGroup.invRev_append] using e

theorem coefficient_positive (s : Syll) : wordResidue (positive s) = (s.2 : ZMod 5) := by
  simp [wordResidue,positive,List.map_replicate,residue,c,nsmul_eq_mul]

theorem residue_reverse (w : Word) :
    wordResidue (FreeGroup.invRev w) = -wordResidue w := by
  induction w with
  | nil => simp [wordResidue]
  | cons x xs ih =>
    have append (a b : Word) :
        wordResidue (a++b)=wordResidue a+wordResidue b := by
      simp [wordResidue]
    rw [FreeGroup.invRev_cons,append,ih]
    obtain ⟨g,b⟩ := x
    cases b <;> simp [wordResidue,FreeGroup.invRev,residue,add_comm]

theorem coefficient_negative (s : Syll) :
    wordResidue (FreeGroup.invRev (positive s)) = -(s.2 : ZMod 5) := by
  rw [residue_reverse,coefficient_positive]

def mirroredPolygon (i : Sheet) : Word :=
  (relator i).reverse.flatMap (fun s =>
    [(1,!(Relative.outgoingSign s))] ++ FreeGroup.invRev (positive s))

theorem mirrored_eq (i : Sheet) :
    FreeGroup.invRev (polygon i)=mirroredPolygon i := by
  fin_cases i <;> decide +kernel

/-- The actual inner-face direction reverses the sign of a positive
cell, and restores the positive direction for a negative cell. -/
theorem signed_scaffold_spelling (d : Cell) (i : Sheet) (h : d.kind=some i) :
    if d.sign then
      FreeGroup.invRev (lead i) ++ FreeGroup.invRev (signed d) =
        mirroredPolygon i ++ FreeGroup.invRev (lead i)
    else
      FreeGroup.invRev (signed d) ++ lead i=lead i ++ polygon i := by
  cases e : d.sign
  · simpa [signed,e,h,FreeGroup.invRev_invRev] using literal_polygon i
  · simpa [signed,e,h,mirrored_eq] using literal_inverse i

#print axioms literal_polygon
#print axioms coefficient_negative
#print axioms signed_scaffold_spelling
end AK3.SSeven.FreeCap.LiteralCorners
