import NoncrossingCap

namespace AK3.SSeven.FreeCap

def C : Letter := (0,false)

theorem cap_of_empty_reduction {w : Word} (r : FreeGroup.Red w []) :
    ∃ ps, Cap (stamp 0 w) [] ps ∧ ((ports ps).map Prod.fst).Nodup := by
  obtain ⟨next,ps,e,k⟩ := extend_cap r _ [] (stamp_letters 0 w)
    (initial_cap _ (stamp_sorted 0 w))
  cases next with
  | nil =>
    exact ⟨ps,k,((k.coverage.map Prod.fst).nodup_iff).mpr (stamp_unique 0 w)⟩
  | cons a rest => simp at e

theorem add_exception_letter {w : Word} (r : FreeGroup.Red w [c]) :
    FreeGroup.Red (w ++ [C]) [] := by
  apply (r.append_append (FreeGroup.Red.refl (L := [C]))).trans
  exact (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := 0) (b := true)).to_red

/-- The outer boundary has a noncrossing inverse pairing using each original
position once after placing the inverse exceptional letter at its end. This
is the pairing on a word, not a construction of a ribbon sphere. -/
theorem collapse_closed_cap (h : yQ = 1) :
    ∃ (ds : List Cell) (ps : List Pairing),
      Cap (stamp 0 (tape ds ++ [C])) [] ps ∧ ((ports ps).map Prod.fst).Nodup := by
  obtain ⟨ds,r⟩ := collapse_cap h
  obtain ⟨ps,p,uniq⟩ := cap_of_empty_reduction (add_exception_letter r)
  exact ⟨ds,ps,p,uniq⟩

def relationFaces (ds : List Cell) : Nat :=
  ds.countP (fun d => d.kind.isSome)

/-- Minimize only the seven kinds of actual relator faces. Order-five discs
are coefficient bookkeeping and do not contribute to the minimum. -/
theorem collapse_minimal_closed_cap (h : yQ = 1) :
    ∃ (ds : List Cell) (ps : List Pairing),
      Cap (stamp 0 (tape ds ++ [C])) [] ps ∧ ((ports ps).map Prod.fst).Nodup ∧
      ∀ es : List Cell, FreeGroup.Red (tape es) [c] →
        relationFaces ds ≤ relationFaces es := by
  classical
  obtain ⟨ds,r⟩ := collapse_cap h
  let P : Nat → Prop := fun n =>
    ∃ es : List Cell, relationFaces es = n ∧ FreeGroup.Red (tape es) [c]
  have ex : ∃ n, P n := ⟨relationFaces ds,ds,rfl,r⟩
  obtain ⟨es,len,red⟩ := Nat.find_spec ex
  obtain ⟨ps,cap,uniq⟩ := cap_of_empty_reduction (add_exception_letter red)
  refine ⟨es,ps,cap,uniq,?_⟩
  intro fs fr
  rw [len]
  exact Nat.find_min' ex ⟨fs,rfl,fr⟩

#print axioms add_exception_letter
#print axioms collapse_closed_cap
#print axioms collapse_minimal_closed_cap
end AK3.SSeven.FreeCap
