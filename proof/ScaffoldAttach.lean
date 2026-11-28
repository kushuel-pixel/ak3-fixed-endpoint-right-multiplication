import ScaffoldPairing

namespace AK3.SSeven.FreeCap.Scaffold
open AK3.SSeven.FreeCap.Vertex

abbrev Occurrence (i : Nat) (ds : List Cell) :=
  {d : Dart // d ∈ allDarts i ds}

def scaffoldOpposite (i : Nat) (ds : List Cell) :
    Equiv.Perm (Occurrence i ds) where
  toFun d := ⟨d.val.flip,opposite_present i ds d.property⟩
  invFun d := ⟨d.val.flip,opposite_present i ds d.property⟩
  left_inv d := Subtype.ext d.val.flip_flip
  right_inv d := Subtype.ext d.val.flip_flip

theorem scaffoldOpposite_ne (i : Nat) (ds : List Cell) (d : Occurrence i ds) :
    scaffoldOpposite i ds d ≠ d := by
  intro h
  exact opposite_distinct d.val (congrArg Subtype.val h)

def InverseLabel (a b : Dart) : Prop :=
  a.letter.1 = b.letter.1 ∧ b.letter.2 = (!a.letter.2)

theorem read_at_lift {d : List Dart} {i : Nat} {l : Letter}
    (h : (letters d)[i]? = some l) :
    ∃ a, d[i]? = some a ∧ a.letter = l := by
  rw [letters,List.getElem?_map] at h
  cases e : d[i]? with
  | none => simp [e] at h
  | some a => exact ⟨a,rfl,by simpa [e] using h⟩

theorem pair_boundary_darts {i : Nat} {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    ∀ p ∈ ps, ∃ a b, (outer i ds)[p.1]? = some a ∧
      (outer i ds)[p.2]? = some b ∧ InverseLabel a b := by
  intro p m
  obtain ⟨g,s,ha,hb⟩ := cap_labels h p m
  rw [←outer_letters i ds] at ha hb
  obtain ⟨a,ea,la⟩ := read_at_lift ha
  obtain ⟨b,eb,lb⟩ := read_at_lift hb
  exact ⟨a,b,ea,eb,by simp [InverseLabel,la,lb]⟩

/-- The exact inside scaffold and outside cap now refer to the same
indexed boundary. The old scaffold opposite pairs remain distinct
from the cap matching; no surgery on the combined map is asserted. -/
theorem collapse_scaffold (h : yQ = 1) :
    ∃ (ds : List Cell) (ps : Edges),
      let w := tape ds ++ [C]
      Walk .root (outer 0 ds) .root ∧
      (∀ f ∈ inner 0 ds, ∃ a, Walk a f a) ∧
      (inner 0 ds).map letters = ds.map (fun d => FreeGroup.invRev (signed d)) ++ [[c]] ∧
      ReductionCap w ps ∧
      (slots ps).Nodup ∧
      (∀ j, j ∈ slots ps ↔ j < (outer 0 ds).length) ∧
      (∀ p ∈ ps, ∃ a b, (outer 0 ds)[p.1]? = some a ∧
        (outer 0 ds)[p.2]? = some b ∧ InverseLabel a b) ∧
      ps.Pairwise (fun p q => ¬ interleave p q) ∧
      Nat.card (Vertices w.length ps) + 1 = ps.length + 2 := by
  obtain ⟨ds,ps,cap,nd,used,_,nc,euler⟩ := collapse_polygon (h := h)
  have hl : (outer 0 ds).length=(tape ds ++ [C]).length := by
    simpa [letters] using congrArg List.length (outer_letters 0 ds)
  refine ⟨ds,ps,outer_walk 0 ds,inner_walk 0 ds,inner_letters 0 ds,cap,nd,
    ?_,pair_boundary_darts cap,nc,euler⟩
  simpa only [hl] using used

#print axioms scaffoldOpposite_ne
#print axioms pair_boundary_darts
#print axioms collapse_scaffold
end AK3.SSeven.FreeCap.Scaffold
