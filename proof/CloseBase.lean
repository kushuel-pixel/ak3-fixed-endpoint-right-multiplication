import NodeInventory

namespace AK3.SSeven.FreeCap.BaseZero
open Equiv Scaffold BandOverlay BandDeletion SewnCount Surgery ScaffoldBands CapSchedule

theorem vertex_lower (ds : List Cell) :
    (nodes 0 ds).length ≤ Nat.card (Orbits (verticesRotation ds)) := by
  classical
  have real (i : Fin (nodes 0 ds).length) :
      ∃ x : Orbits (verticesRotation ds), vertexLabel ds x = (nodes 0 ds)[i.val] := by
    obtain ⟨d,hd,he⟩ := nodes_targets 0 ds _ (List.getElem_mem i.isLt)
    obtain ⟨x,hx⟩ := core_target_realized ds d hd
    exact ⟨x,hx.trans he⟩
  let f (i : Fin (nodes 0 ds).length) := Classical.choose (real i)
  have inj : Function.Injective f := by
    intro i j e
    have h := (Classical.choose_spec (real i)).symm.trans
      ((congrArg (vertexLabel ds) e).trans (Classical.choose_spec (real j)))
    exact Fin.ext ((nodes_unique 0 ds).eq_of_getElem_eq i.isLt j.isLt h)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem base_zero (ds : List Cell) : gap (verticesRotation ds) (baseBands ds)=0 := by
  have upper := gap_nonnegative (verticesRotation ds) (baseBands ds)
    (proper_of_used (base_unique ds))
  have lower := vertex_lower ds
  have cnt := nodes_count 0 ds
  apply (base_zero_iff ds).mpr
  unfold gap Switch.deficit at upper
  rw [base_component_one,base_edge_count,base_face_count] at upper
  omega

/-- The exact exterior trace can be attached and the old scaffold bands
then erased with zero total Euler deficit on the fixed vertex slots. -/
theorem collapse_seam_zero (h : yQ=1) :
    ∃ (ds : List Cell) (p : Perm (Boundary ds)) (tr : List (Boundary ds×Boundary ds)),
      Safe (readOuter ds) (perimeter ds).formPerm p tr ∧
      (used tr).Perm (perimeter ds) ∧
      gap (verticesRotation ds) (bandPorts tr)=0 := by
  obtain ⟨ds,p,tr,hp,_,hu,_⟩ := collapse_exterior_schedule h
  exact ⟨ds,p,tr,hp,hu,actual_safe_erase ds hu hp (base_zero ds)⟩

#print axioms vertex_lower
#print axioms base_zero
#print axioms collapse_seam_zero
end AK3.SSeven.FreeCap.BaseZero
