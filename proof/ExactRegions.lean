import RegionChange

namespace AK3.SSeven.FreeCap.FaceRegions
open Equiv SewnCount SlotPrune Switch BandOverlay BandDeletion CapSchedule ScaffoldBands Surgery Scaffold ComponentCensus

noncomputable def fullFaces (ds : List Cell) (tr : List (Boundary ds×Boundary ds)) :
    Perm (Augmented ds) := verticesRotation ds * edgeAfter ds tr

noncomputable def removed (ds : List Cell) : Perm (Augmented ds) := edgeAfter ds []

theorem removed_sq (ds : List Cell) : removed ds*removed ds=1 := by
  have sq : originalMate ds*originalMate ds=1 := by
    apply Equiv.ext
    exact originalMate_twice ds
  have one : aug (1 : Perm (Original ds)) (1 : Perm (Boundary ds))=1 := by
    apply Equiv.ext
    intro x
    obtain ⟨q,rfl⟩ := addPorts.surjective x
    rcases q with x|b
    · simp only [aug_lift,Perm.one_apply]
    · change aug (1 : Perm (Original ds)) (1 : Perm (Boundary ds)) (port b)=port b
      simp
  change aug (originalMate ds) 1 * aug (originalMate ds) 1=1
  rw [aug_prod,sq,mul_one,one]

theorem after_exact (ds : List Cell) (tr : List (Boundary ds×Boundary ds))
    (all : (used tr).Perm (perimeter ds)) :
    fullFaces ds tr * removed ds = faces (verticesRotation ds) (bandPorts tr) := by
  have sq : originalMate ds*originalMate ds=1 := by
    apply Equiv.ext
    exact originalMate_twice ds
  unfold fullFaces removed edgeAfter faces
  rw [mul_assoc,aug_prod,sq,exact_retained_mates ds all]
  simp [bandPerm]

abbrev FullRegions (ds : List Cell) (tr : List (Boundary ds×Boundary ds)) :=
  Mix (fullFaces ds tr) (removed ds)

noncomputable def innerRegion (ds : List Cell) (tr : List (Boundary ds×Boundary ds))
    (f : FaceId ds) : FullRegions ds tr :=
  mrep _ _ (.inr (start f))

theorem innerRegion_slot (ds : List Cell) {tr : List (Boundary ds×Boundary ds)}
    {p : Perm (Boundary ds)} (h : Safe (readOuter ds) (perimeter ds).formPerm p tr) (i : Place ds) :
    mrep (fullFaces ds tr) (removed ds) (.inr i) = innerRegion ds tr i.1 := by
  apply Quot.sound
  apply Or.inl
  unfold fullFaces
  rw [actual_overlay_stage ds h]
  exact (inner_cycles _ _ i (start i.1)).mpr ((same_face i (start i.1)).mpr rfl)

noncomputable def reducedFaceRegion (ds : List Cell) (tr : List (Boundary ds×Boundary ds))
    (all : (used tr).Perm (perimeter ds)) :
    Orbits (actualRotation ds * mateOnPorts ds tr) → FullRegions ds tr :=
  Quotient.lift (fun i => mrep (fullFaces ds tr) (removed ds) i.val)
    (by
      intro x y e
      have eq : prune (fullFaces ds tr * removed ds) (extra ds) =
          actualRotation ds * mateOnPorts ds tr := by
        rw [after_exact ds tr all]
        exact exact_face_prune ds all
      have ret : (prune (fullFaces ds tr * removed ds) (extra ds)).SameCycle x y :=
        eq.symm ▸ e
      have w := (project_same (fullFaces ds tr * removed ds) (extra ds) x y).mp ret
      exact congrArg (afterToBefore (fullFaces ds tr) (removed ds))
        (Quot.sound (Or.inl w)))

#print axioms after_exact
#print axioms innerRegion_slot
#print axioms reducedFaceRegion
end AK3.SSeven.FreeCap.FaceRegions
