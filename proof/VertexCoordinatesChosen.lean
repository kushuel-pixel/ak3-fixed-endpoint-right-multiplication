import KeptCounts

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open Curvature hiding tape
open scoped Classical
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}
variable (s : Live ds p es live) (k : Solid p es) (e : Orbits (chosenVertex s k))

abbrev RetainedVertex :=
  {o : Orbits (chosenVertex s k) // ∃ d, vertexClass s k d=o ∧ (keepChosen s k e).keep d}

noncomputable def vertexBase (o : RetainedVertex s k e) : ChosenDart p es live k :=
  Classical.choose o.property

theorem vertexBase_prop (o : RetainedVertex s k e) :
    vertexClass s k (vertexBase s k e o)=o.val ∧
      (keepChosen s k e).keep (vertexBase s k e o) := Classical.choose_spec o.property

noncomputable def selectedVertexTag (d : KeptDart (keepChosen s k e)) : RetainedVertex s k e :=
  ⟨vertexClass s k d.val,⟨d.val,rfl,d.property⟩⟩

noncomputable def vertexWidth (o : RetainedVertex s k e) :=
  rowLength (chosenVertex s k) (vertexBase s k e o)

theorem vertexWidth_eq (o : RetainedVertex s k e) : vertexWidth s k e o=orbitDegree s k o.val := by
  have h := (orbitCoords_card (chosenVertex s k) (vertexBase s k e o)).symm
  change vertexWidth s k e o = orbitDegree s k (vertexClass s k (vertexBase s k e o)) at h
  rwa [(vertexBase_prop s k e o).1] at h

noncomputable def chosenVertexIndex (o : RetainedVertex s k e) :
    Fin (vertexWidth s k e o) ≃ Fiber (selectedVertexTag s k e) o := by
  let v := chosenVertex s k
  let R := keepChosen s k e
  let a := vertexBase s k e o
  let h := vertexBase_prop s k e o
  let E := orbitCoords v a
  let I : {b : ChosenDart p es live k // pointClass v b=pointClass v a} ≃
      Fiber (selectedVertexTag s k e) o :=
    { toFun := fun b => ⟨⟨b.val,(keep_constant_on_class s k e a b.val b.property.symm).mp h.2⟩,
         Subtype.ext (b.property.trans h.1)⟩
      invFun := fun d => ⟨d.val.val,(congrArg Subtype.val d.property).trans h.1.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact E.trans I

noncomputable def geometricVertexPosition :
    (Σ o : RetainedVertex s k e, Fin (vertexWidth s k e o)) ≃ KeptDart (keepChosen s k e) :=
  (Equiv.sigmaCongrRight (chosenVertexIndex s k e)).trans
    (censusEquiv (selectedVertexTag s k e)).symm

theorem geometric_vertex_tag (o : RetainedVertex s k e) (j : Fin (vertexWidth s k e o)) :
    selectedVertexTag s k e (geometricVertexPosition s k e ⟨o,j⟩)=o :=
  (chosenVertexIndex s k e o j).property

theorem geometric_vertex_step (o : RetainedVertex s k e) (j : Fin (vertexWidth s k e o)) :
    (geometricVertexPosition s k e ⟨o,rayNext j⟩).val =
      (chosenDarts s k).vertex (geometricVertexPosition s k e ⟨o,j⟩).val := by
  exact orbitCoords_next (chosenVertex s k) (vertexBase s k e o) j

theorem geometric_ordinary_degree
    (zero : ∀ o, o≠e → phaseOnRim (chosenRim s k o) live=0)
    (o : RetainedVertex s k e) (ord : o.val≠e) : 3≤vertexWidth s k e o := by
  have h := vertexBase_prop s k e o
  rw [vertexWidth_eq,←h.1]
  exact ordinary_kept_degree s k e zero ⟨vertexBase s k e o,h.2⟩ (fun eq => ord (h.1.symm.trans eq))

#print axioms geometricVertexPosition
#print axioms geometric_vertex_step
#print axioms geometric_ordinary_degree
end AK3.SSeven.FreeCap.RawChart
