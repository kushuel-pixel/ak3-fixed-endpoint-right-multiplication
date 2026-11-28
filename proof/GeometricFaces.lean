import FaceCoordinatesChosen

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open Curvature hiding tape
open scoped Classical
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}
variable (s : Live ds p es live) (k : Solid p es)

abbrev FaceClass := Orbits (chosenDarts s k).forward

noncomputable def chosenFaceTag (a : ChosenDart p es live k) : FaceClass s k :=
  Quotient.mk _ a

noncomputable def chosenFaceSheet (f : FaceClass s k) : Sheet :=
  (chartRead (Quotient.out f).val.val).1

noncomputable def chosenFaceIndex (f : FaceClass s k) :
    Fin (relator (chosenFaceSheet s k f)).length ≃ Fiber (chosenFaceTag s k) f :=
  (physicalFaceIndex s k (Quotient.out f)).symm.trans
    { toFun := fun a => ⟨a.val,(Quotient.sound a.property).symm.trans (Quotient.out_eq f)⟩
      invFun := fun a => ⟨a.val,Quotient.exact ((Quotient.out_eq f).trans a.property.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable def geometricFacePosition :
    (Σ f : FaceClass s k, Fin (relator (chosenFaceSheet s k f)).length) ≃ ChosenDart p es live k :=
  (Equiv.sigmaCongrRight (chosenFaceIndex s k)).trans (censusEquiv (chosenFaceTag s k)).symm

theorem geometric_face_sheet (f : FaceClass s k) (i : Fin (relator (chosenFaceSheet s k f)).length) :
    (chartRead (geometricFacePosition s k ⟨f,i⟩).val.val).1=chosenFaceSheet s k f := by
  let a := (physicalFaceIndex s k (Quotient.out f)).symm i
  exact (face_read_constant s k a.property).1.symm

theorem geometric_face_index (f : FaceClass s k) (i : Fin (relator (chosenFaceSheet s k f)).length) :
    rayStart (chartRead (geometricFacePosition s k ⟨f,i⟩).val.val) 1=i.val := by
  exact congrArg (fun j : Fin (relator (chosenFaceSheet s k f)).length => j.val)
    ((physicalFaceIndex s k (Quotient.out f)).apply_symm_apply i)

#print axioms geometricFacePosition
#print axioms geometric_face_sheet
#print axioms geometric_face_index
end AK3.SSeven.FreeCap.RawChart
