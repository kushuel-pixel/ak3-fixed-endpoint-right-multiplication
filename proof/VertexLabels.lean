import CyclicWalk

namespace AK3.SSeven.FreeCap.BaseZero
open Equiv CapSchedule Scaffold BandOverlay BandDeletion SewnCount Surgery ScaffoldBands Switch

def nodeOf (ds : List Cell) : Augmented ds → Node
  | .inl (k,false) => (originalDart ds (.inl k)).source
  | .inl (k,true) => (originalDart ds (.inl k)).target
  | .inr i => (originalDart ds (.inr i)).source

theorem source_original (ds : List Cell) (a : Original ds) :
    nodeOf ds (addPorts (.inl a)) = (originalDart ds a).source := by
  cases a <;> rfl

theorem target_after_overlay (ds : List Cell) (a : Original ds) :
    nodeOf ds (overlay (perimeter ds).formPerm (faceForward ds) (addPorts (.inl a))) =
      (originalDart ds a).target := by
  rcases a with k|i
  · rfl
  · exact inner_next ds i

theorem mate_flips_dart (ds : List Cell) (a : Original ds) :
    originalDart ds (originalMate ds a)=(originalDart ds a).flip := by
  change ((attachEquiv ds) (originalMate ds a)).val = _
  simp only [originalMate,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem rotation_preserves_node (ds : List Cell) (a : Augmented ds) :
    nodeOf ds (verticesRotation ds a)=nodeOf ds a := by
  obtain ⟨t,rfl⟩ := addPorts.surjective a
  rcases t with x|j
  · change nodeOf ds (overlay (perimeter ds).formPerm (faceForward ds)
        (aug (originalMate ds) 1 (addPorts (.inl x)))) = _
    rw [aug_lift,target_after_overlay,mate_flips_dart,source_original]
    rfl
  · change nodeOf ds (overlay (perimeter ds).formPerm (faceForward ds)
        (aug (originalMate ds) 1 (port j))) = nodeOf ds (port j)
    rw [aug_port,Perm.one_apply,overlay_port]
    exact outer_next ds j

noncomputable def vertexLabel (ds : List Cell) : Orbits (verticesRotation ds) → Node :=
  Quotient.lift (nodeOf ds) (fun _ _ h =>
    same_from_step (fun a => (rotation_preserves_node ds a).symm) h)

theorem realized_from_dart (ds : List Cell) (a : Original ds) :
    ∃ x : Orbits (verticesRotation ds), vertexLabel ds x = (originalDart ds a).source :=
  ⟨Quotient.mk _ (addPorts (.inl a)),source_original ds a⟩

theorem core_target_realized (ds : List Cell) (d : Dart) (m : d∈core 0 ds) :
    ∃ x : Orbits (verticesRotation ds), vertexLabel ds x=d.target := by
  let o : Occurrence 0 ds := ⟨d,core_present 0 ds m⟩
  let f := scaffoldOpposite 0 ds o
  let a := (attachEquiv ds).symm f
  obtain ⟨x,e⟩ := realized_from_dart ds a
  refine ⟨x,e.trans ?_⟩
  change ((attachEquiv ds) ((attachEquiv ds).symm f)).val.source=d.target
  rw [Equiv.apply_symm_apply]
  rfl

#print axioms rotation_preserves_node
#print axioms core_target_realized
end AK3.SSeven.FreeCap.BaseZero
