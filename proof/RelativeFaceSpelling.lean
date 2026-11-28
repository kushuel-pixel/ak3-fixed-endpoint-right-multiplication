import RelativeBoundary

namespace AK3.SSeven.Relative
noncomputable section

def vertexLetter (s : Syll) : RawLetter :=
  if s.1=0 then .Y (s.2:ZMod 5) else .V (s.2:ZMod 5)

def outgoingSign (s : Syll) : Bool := decide (s.1=0)

def polygonTape (i : Sheet) : List RawLetter :=
  (relator i).flatMap fun s => [vertexLetter s,.T (outgoingSign s)]

def leadTape (i : Sheet) : List RawLetter :=
  if i=3 then [.T true] else []

/-- The relative polygon reads one coefficient followed by one signed T per
syllable. Only sheet 3 needs a cyclic shift of one stable letter. -/
theorem polygon_spelling (i : Sheet) :
    relativeFaceTape i ++ leadTape i = leadTape i ++ polygonTape i := by
  fin_cases i <;> decide +kernel

theorem polygon_value (i : Sheet) :
    rel i = rawWord (leadTape i) * rawWord (polygonTape i) * (rawWord (leadTape i))⁻¹ := by
  have eq := congrArg rawWord (polygon_spelling i)
  simp only [rawWord_append,relativeFaceTape_eval] at eq
  calc
    rel i = rel i * rawWord (leadTape i) * (rawWord (leadTape i))⁻¹ := by group
    _ = _ := by rw [eq]

def nonzeroCorners (i : Sheet) : Bool := (relator i).all (fun s => decide (0 < s.2 ∧ s.2 < 5))
def cyclicPairs (i : Sheet) := (relator i).zip ((relator i).drop 1 ++ (relator i).take 1)
def alternatingBoundary (i : Sheet) : Bool :=
  (cyclicPairs i).all (fun p => decide (p.1.1≠p.2.1))

theorem all_polygon_corners (i : Sheet) :
    nonzeroCorners i=true ∧ alternatingBoundary i=true := by
  fin_cases i <;> decide +kernel

theorem negative_outgoing_sign (i : Sheet) {a b : Syll} (edge : (a,b) ∈ cyclicPairs i) :
    !(outgoingSign a) = outgoingSign b := by
  have D := List.all_eq_true.mp (all_polygon_corners i).2 (a,b) edge
  have h : a.1 ≠ b.1 := of_decide_eq_true D
  obtain ⟨a,e⟩ := a
  obtain ⟨b,f⟩ := b
  fin_cases a <;> fin_cases b <;> first | contradiction | rfl

#print axioms polygon_value
#print axioms negative_outgoing_sign
end
end AK3.SSeven.Relative
