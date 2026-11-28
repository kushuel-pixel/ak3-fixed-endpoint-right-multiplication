import CapMatching

namespace AK3.SSeven.FreeCap.Vertex

def interleave (p q : Nat × Nat) : Prop :=
  (p.1<q.1 ∧ q.1<p.2 ∧ p.2<q.2) ∨ (q.1<p.1 ∧ p.1<q.2 ∧ q.2<p.2)

theorem shift_lt_iff {k a b : Nat} : shift k a < shift k b ↔ a < b := by
  unfold shift
  split_ifs <;> omega

theorem cap_no_cross {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    ps.Pairwise (fun p q => ¬ interleave p q) := by
  induction h with
  | empty => exact .nil
  | add pre tail g b p ih =>
    unfold insert
    refine .cons ?_ ?_
    · intro q m h
      rcases h with ⟨a,b,_⟩ | ⟨_,a,b⟩ <;>
        change _ < _ at a b <;> omega
    · rw [List.pairwise_map]
      exact ih.imp (fun h => by
        simpa only [interleave,shift_lt_iff] using h)

/-- The exact cancellation tape from a hypothetical collapse has a
noncrossing inverse matching on all sides with no repeated side, and the
resulting corner quotient has Euler count two with one face. -/
theorem collapse_polygon {h : yQ = 1} :
    ∃ (ds : List Cell) (ps : Edges),
      let w := tape ds ++ [C]
      ReductionCap w ps ∧ (slots ps).Nodup ∧ (∀ i, i ∈ slots ps ↔ i < w.length) ∧
        (∀ p ∈ ps, ∃ (g : Fin 2) (b : Bool), w[p.1]? = some (g,b) ∧ w[p.2]? = some (g,!b)) ∧
        ps.Pairwise (fun p q => ¬ interleave p q) ∧
        Nat.card (Vertices w.length ps) + 1 = ps.length + 2 := by
  obtain ⟨ds,ps,p,e⟩ := collapse_cap_euler h
  exact ⟨ds,ps,p,cap_no_repeat p,cap_uses_every_side p,cap_labels p,cap_no_cross p,e⟩

#print axioms cap_no_cross
#print axioms collapse_polygon
end AK3.SSeven.FreeCap.Vertex
