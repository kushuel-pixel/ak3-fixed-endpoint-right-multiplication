import RelativeTapes

namespace AK3.SSeven.Relative
open Monoid.Coprod
noncomputable section

def rawFlip : RawLetter → RawLetter
  | .Y e => .Y (-e)
  | .V e => .V (-e)
  | .T b => .T (!b)

def rawBack (w : List RawLetter) := w.reverse.map rawFlip

theorem rawFlip_val (l : RawLetter) : rawEval (rawFlip l) = (rawEval l)⁻¹ := by
  cases l with
  | Y e =>
    change coeffIn (inl ((Multiplicative.ofAdd e : C5)⁻¹)) = _
    simp [rawEval,map_inv]
  | V e =>
    change coeffIn (inr ((Multiplicative.ofAdd e : C5)⁻¹)) = _
    simp [rawEval,map_inv]
  | T b => cases b <;> simp [rawFlip,rawEval]

theorem rawBack_val (w : List RawLetter) : rawWord (rawBack w) = (rawWord w)⁻¹ := by
  induction w with
  | nil => simp [rawBack,rawWord]
  | cons a w ih =>
    have e : rawBack (a::w) = rawBack w ++ [rawFlip a] := by
      simp [rawBack,List.reverse_cons]
    rw [e,rawWord_append,ih]
    simp [rawWord,rawFlip_val,mul_inv_rev]

def TapeCell.signedFace (c : TapeCell) : List RawLetter :=
  if c.positive then relativeFaceTape c.sheet else rawBack (relativeFaceTape c.sheet)

def TapeCell.boundary (c : TapeCell) : List RawLetter :=
  c.stem ++ c.signedFace ++ rawBack c.stem

theorem TapeCell.boundary_eval (c : TapeCell) :
    rawWord c.boundary = c.toBased.read := by
  have e : rawWord c.signedFace =
      if c.positive then rel c.sheet else (rel c.sheet)⁻¹ := by
    cases s : c.positive <;> simp [TapeCell.signedFace,s,relativeFaceTape_eval,rawBack_val]
  cases t : c.positive <;> simp [TapeCell.boundary,TapeCell.toBased,BasedCell.read,rawWord_append,e,rawBack_val,t,mul_assoc]

theorem flattened_cells_eval (cs : List TapeCell) :
    rawWord (cs.flatMap TapeCell.boundary) = readTapeCells cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change rawWord (c.boundary ++ cs.flatMap TapeCell.boundary) =
      c.toBased.read * readTapeCells cs
    rw [rawWord_append,c.boundary_eval,ih]

/-- Finite algebraic boundary evidence, before any gluing or planarity
argument. Only the seven signed relation faces contribute to the count. -/
theorem collapse_minimal_boundary (h : yQ=1) :
    ∃ cs : List TapeCell, cs≠[] ∧
      rawWord (cs.flatMap TapeCell.boundary)=rawWord [.Y 1] ∧
      ∀ ds : List TapeCell, rawWord (ds.flatMap TapeCell.boundary)=rawWord [.Y 1] →
        cs.length ≤ ds.length := by
  have y : rawWord [.Y 1] = yA := by simp [rawWord,rawEval,yA,coeffY,torsionGen]
  obtain ⟨ws,_,val⟩ := collapse_literal_tapes h
  let P : Nat → Prop := fun n => ∃ ps : List TapeCell, ps.length=n ∧ readTapeCells ps=yA
  have ex : ∃ n, P n := ⟨ws.length,ws,rfl,val⟩
  classical
  obtain ⟨cs,len,eq⟩ := Nat.find_spec ex
  refine ⟨cs,?_,by rw [flattened_cells_eval,eq,y],?_⟩
  · intro e
    subst cs
    exact yA_ne eq.symm
  · intro ds de
    rw [flattened_cells_eval,y] at de
    rw [len]
    exact Nat.find_min' ex ⟨ds,rfl,de⟩

#print axioms rawBack_val
#print axioms collapse_minimal_boundary
end
end AK3.SSeven.Relative
