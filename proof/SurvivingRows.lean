import SupportTransfer

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule Switch SlotPrune Surgery

abbrev OldRows {ds : List Cell} (f g : FaceId ds) :=
  {r : FaceId ds // r≠f ∧ r≠g}

abbrev OldPlaces {ds : List Cell} (f g : FaceId ds) :=
  Σ r : OldRows f g, Slot r.val

def bringSlot {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (x : OldPlaces f g) :
    Outside (boxesOf f g u) :=
  ⟨.inr ⟨x.1.val,x.2⟩,(outside_inner_iff f g u opp non _).mpr x.1.property⟩

theorem brought_injective {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) :
    Function.Injective (bringSlot f g u opp non) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have e' : (⟨a.val,i⟩ : Place ds)=⟨b.val,j⟩ := Sum.inr.inj (congrArg Subtype.val e)
  have aEq : a=b := Subtype.ext (congrArg Sigma.fst e')
  subst b
  have jEq : i=j := eq_of_heq (Sigma.mk.inj_iff.mp e').2
  subst j
  rfl

theorem retained_label_exact {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (x : OldPlaces f g) :
    exactLabel ds (bringSlot f g u opp non x).val = Anchored.read ⟨x.1.val,x.2⟩ := rfl

noncomputable def putBackException {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (i : Sheet) (s : Bool) (hf : Anchored.rowWord f=faceWord i s)
    (hg : Anchored.rowWord g=faceWord i (!s)) : Outside (boxesOf f g u) :=
  ⟨.inr (start (Anchored.exceptionRow ds)),exception_survives f g u i s hf hg⟩

theorem surviving_exception_letter {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (i : Sheet) (s : Bool) (hf : Anchored.rowWord f=faceWord i s)
    (hg : Anchored.rowWord g=faceWord i (!s)) :
    exactLabel ds (putBackException f g u i s hf hg).val = c := by
  change Anchored.read (start (Anchored.exceptionRow ds)) = c
  have h := physical_read (Anchored.exceptionRow ds) 0
  have z : atSlot (Anchored.exceptionRow ds) 0=⟨0,face_nonempty _⟩ := by
    apply Fin.ext
    simp [atSlot]
  rw [z,Anchored.exception_read_inner] at h
  exact h

/-- A later selected component can be represented by original face
IDs. Since it omits a removed original face, the count strictly
decreases, independently of any other components the cut creates. -/
theorem strictly_fewer_faces {ds : List Cell} {X : Type} [Fintype X]
    (f g : FaceId ds) (e : X → OldRows f g) (inj : Function.Injective e) :
    Fintype.card X < Fintype.card (FaceId ds) := by
  apply Fintype.card_lt_of_injective_of_notMem (fun x => (e x).val)
    (fun _ _ eq => inj (Subtype.ext eq)) (b := f)
  rintro ⟨x,eq⟩
  exact (e x).property.1 eq

#print axioms brought_injective
#print axioms surviving_exception_letter
#print axioms strictly_fewer_faces
end AK3.SSeven.FreeCap.ReducedPreparation
