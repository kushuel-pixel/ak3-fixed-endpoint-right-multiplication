import CapVertexEquiv

namespace AK3.SSeven.FreeCap.Vertex

inductive ReductionCap : Word → Edges → Prop
  | empty : ReductionCap [] []
  | add (pre tail : Word) (g : Fin 2) (b : Bool) {ps : Edges} :
      ReductionCap (pre ++ tail) ps →
      ReductionCap (pre ++ (g,b)::(g,!b)::tail) (insert pre.length ps)

theorem reduction_cap {w : Word} (r : FreeGroup.Red w []) : ∃ ps, ReductionCap w ps := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.empty⟩
  | head s _ ih =>
    obtain ⟨ps,p⟩ := ih
    cases s
    exact ⟨_,.add _ _ _ _ p⟩

theorem cap_valid {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    Valid w.length ps := by
  induction h with
  | empty => simp [Valid]
  | @add pre tail g b ps _ ih =>
    have hk : pre.length≤(pre++tail).length := by simp
    have e : (pre ++ (g,b)::(g,!b)::tail).length = (pre++tail).length+2 := by
      simp; omega
    rw [e]
    exact insert_valid hk ih

theorem cap_side_count {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    w.length=2*ps.length := by
  induction h with
  | empty => rfl
  | add pre tail g b _ ih =>
    simp [insert] at *
    omega

noncomputable def baseEquiv : Vertices 0 [] ≃ Fin 1 where
  toFun := fun _ => 0
  invFun := fun _ => Quot.mk _ 0
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (Fin.ext (by have ha := a.isLt; change 0 = a.val; omega))
  right_inv := fun _ => Subsingleton.elim _ _

/-- Cap vertices are the actual quotient of the polygon corners by the
side identifications, not an independently assigned count. -/
theorem cap_vertices {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    Nonempty (Vertices w.length ps ≃ Fin (ps.length+1)) := by
  induction h with
  | empty => exact ⟨baseEquiv⟩
  | @add pre tail g b ps p ih =>
    obtain ⟨e⟩ := ih
    have hk : pre.length≤(pre++tail).length := by simp
    have hv := cap_valid p
    have ins : (insert pre.length ps).length = ps.length+1 := by simp [insert]
    have len : (pre ++ (g,b)::(g,!b)::tail).length = (pre++tail).length+2 := by
      simp; omega
    rw [len,ins]
    exact ⟨(vertexEquiv hk hv).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm)⟩

theorem cap_euler {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    Nat.card (Vertices w.length ps) + 1 = ps.length + 2 := by
  obtain ⟨e⟩ := cap_vertices h
  rw [Nat.card_congr e,Nat.card_fin]

/-- One filled boundary polygon closed by the cancellation cap has the
spherical Euler count. The discs and bands before the outside closure
are not yet represented by this polygon quotient. -/
theorem collapse_cap_euler (h : yQ=1) :
    ∃ (ds : List Cell) (ps : Edges),
      ReductionCap (tape ds ++ [C]) ps ∧
      Nat.card (Vertices (tape ds ++ [C]).length ps) + 1 = ps.length + 2 := by
  obtain ⟨ds,red⟩ := collapse_cap h
  obtain ⟨ps,cap⟩ := reduction_cap (add_exception_letter red)
  exact ⟨ds,ps,cap,cap_euler cap⟩

#print axioms reduction_cap
#print axioms cap_vertices
#print axioms collapse_cap_euler
end AK3.SSeven.FreeCap.Vertex
