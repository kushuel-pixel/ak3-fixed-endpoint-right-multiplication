import SurgeryScaffold

namespace AK3.SSeven.FreeCap.Surgery
open AK3.SSeven.FreeCap.Vertex
open AK3.SSeven.FreeCap.Scaffold

instance (ds : List Cell) : Finite (Occurrence 0 ds) :=
  Finite.of_injective (fun d => (⟨d.val, by simpa using d.property⟩ : (allDarts 0 ds).toFinset))
    (fun _ _ e => Subtype.ext (congrArg (fun z : (allDarts 0 ds).toFinset => (z.val : Dart)) e))

theorem boundary_iff_mem {ds : List Cell} {x : Occurrence 0 ds} :
    OnBoundary ds x ↔ x.val ∈ outer 0 ds := by
  constructor
  · rintro ⟨j,rfl⟩
    exact List.getElem_mem j.isLt
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,hi⟩,Subtype.ext e⟩

theorem keep_iff_inner {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (x : Occurrence 0 ds) :
    (concreteWiring h).keep x ↔ x.val ∈ (inner 0 ds).flatten := by
  change ¬ OnBoundary ds x ↔ _
  rw [boundary_iff_mem]
  have joined := List.mem_append.mp x.property
  have disj := (List.nodup_append.mp (dart_nodup 0 ds)).2.2
  exact ⟨fun h => joined.resolve_left h,fun h g => disj _ g _ h rfl⟩

abbrev InnerDart (ds : List Cell) := {d : Dart // d ∈ (inner 0 ds).flatten}

def innerEquiv {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    (concreteWiring h).Retained ≃ InnerDart ds where
  toFun x := ⟨x.val.val,(keep_iff_inner h x.val).mp x.property⟩
  invFun x :=
    let d : Occurrence 0 ds := ⟨x.val,List.mem_append_right _ x.property⟩
    ⟨d,(keep_iff_inner h d).mpr x.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

noncomputable def innerOpposite {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) : Equiv.Perm (InnerDart ds) :=
  (innerEquiv h).symm.trans ((concreteWiring h).sewnOpposite.trans (innerEquiv h))

theorem inner_sewn_twice {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (a : InnerDart ds) :
    innerOpposite h (innerOpposite h a) = a := by
  simp only [innerOpposite,Equiv.trans_apply,Equiv.symm_apply_apply]
  change innerEquiv h ((concreteWiring h).next
    ((concreteWiring h).next ((innerEquiv h).symm a))) = a
  rw [Wiring.next_next,Equiv.apply_symm_apply]

theorem inner_sewn_read {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (a : InnerDart ds) :
    (innerOpposite h a).val.letter = reflected a.val.letter :=
  (concreteWiring h).sewn_read ((innerEquiv h).symm a)

theorem inner_sewn_no_fixed {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (a : InnerDart ds) :
    innerOpposite h a ≠ a := by
  intro e
  apply (concreteWiring h).sewn_no_fixed ((innerEquiv h).symm a)
  have eq := congrArg (innerEquiv h).symm e
  simpa [innerOpposite] using eq

/-- Actual outer-seam surgery induces a fixed-point-free opposite
permutation on exactly the signed relator and exceptional inner darts. -/
theorem collapse_sewn (h : yQ = 1) :
    ∃ (ds : List Cell) (ps : Edges) (cap : ReductionCap (tape ds ++ [C]) ps),
      (inner 0 ds).map letters = ds.map (fun d => FreeGroup.invRev (signed d)) ++ [[c]] ∧
      (∀ f ∈ inner 0 ds, ∃ a, Walk a f a) ∧
      ∀ a, innerOpposite cap (innerOpposite cap a)=a ∧ innerOpposite cap a≠a ∧
        (innerOpposite cap a).val.letter=reflected a.val.letter := by
  obtain ⟨ds,ps,cap⟩ := collapse_polygon (h := h)
  exact ⟨ds,ps,cap.1,inner_letters 0 ds,inner_walk 0 ds,fun a =>
    ⟨inner_sewn_twice cap.1 a,inner_sewn_no_fixed cap.1 a,inner_sewn_read cap.1 a⟩⟩

#print axioms keep_iff_inner
#print axioms inner_sewn_twice
#print axioms collapse_sewn
end AK3.SSeven.FreeCap.Surgery
