import ReducedOrbit

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule Switch SlotPrune Surgery

/-- A deterministic adapter for the smaller signed planar diagram.
It preserves old face IDs, original reads and the one-letter
exception. It does not claim the existence of a charged boundary in
this diagram; that is a separate assembly step. -/
theorem ready_reduced {ds : List Cell} {es : BandList ds}
    (pl : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (f g : FaceId ds) (u : Slot f) (ne : f≠g) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (stable : Anchored.stable ⟨f,u⟩)
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    let B := boxesOf f g u
    let V := Outside B
    let r := prune (surgeryRotation f g u) (· ∉ nested B)
    ∃ (out : BandList ds) (m : Perm V),
      deficit (Nat.card (Orbits r)) out.length
        (Nat.card (Orbits (r*m))) (Nat.card (Mix r m))=0 ∧
      (∀ x : V, (r x).val=duel ds x.val) ∧
      (∀ x : V, x.val∈used out ↔ x.val∈used es) ∧
      (∀ x : V, x.val∈used out → exactLabel ds (m x).val=reflected (exactLabel ds x.val)) ∧
      ∃ x : V, x.val=.inr (start (Anchored.exceptionRow ds)) ∧
        x.val∈used out ∧ exactLabel ds x.val=c := by
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  have non := actual_tasks_nonempty f g u i s hf hg
  obtain ⟨rest,out,nd,gone,pull,trace,sign,z,_,_,_⟩ :=
    actual_literal_removal pl sg f g ne u i s hf hg stable shared
  have exc := surviving_exception_active pl f g u i s hf hg pull trace
  exact ⟨out,outsideMate nd gone,z,surviving_rotation f g u ne opp non,
    actual_support_preserved f g u opp non pull trace,outside_inverse_labels nd gone sign,
    putBackException f g u i s hf hg,rfl,exc⟩

#print axioms ready_reduced
end AK3.SSeven.FreeCap.ReducedPreparation
