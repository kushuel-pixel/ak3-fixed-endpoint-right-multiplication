import WrappedCharges

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule SeamBoundary Dipole Switch BandDeletion SlotPrune

/-- Final combined application to the actual sewn diagram. The same
intermediate matching has all non-common and both wraparound angle
cancellations. The output has the signed matching and zero Euler
deficit after both original face supports have been removed. -/
theorem actual_literal_removal {ds : List Cell} {es : BandList ds}
    (pl : Stage ds [] es) (signedEs : Signed (exactLabel ds) es)
    (f g : FaceId ds) (ne : f≠g) (u : Slot f) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (st : Anchored.stable ⟨f,u⟩)
    (shared : bandPerm es (sideF f u)=sideG f g u) :
    let a := sideF f u
    let b := sideG f g u
    let todo := literalPairs f g u
    let boxes := mirrorPackets a b todo
    let q := surgeryRotation f g u
    ∃ (rest out : BandList ds) (nd : (used out).Nodup)
      (gone : ∀ d∈nested boxes, d∉used out),
      Pull (duel ds) es a b rest ∧ Suppression q todo rest out ∧ Signed (exactLabel ds) out ∧
      (let p := prune q (· ∉ nested boxes)
       let m := outsideMate nd gone
       deficit (Nat.card (Orbits p)) out.length
         (Nat.card (Orbits (p*m))) (Nat.card (Mix p m))=0) ∧
      (∀ e∈todo, (faces q rest).SameCycle (q e.1) e.2 ∧
        afterCoeff ds e.1 + beforeCoeff ds e.2=0) ∧
      ((faces q rest).SameCycle (duel ds a) b ∧ afterCoeff ds a + beforeCoeff ds b=0) ∧
      ((faces q rest).SameCycle (duel ds b) a ∧ afterCoeff ds b + beforeCoeff ds a=0) := by
  obtain ⟨rest,out,nd,gone,pull,steps,sig,eul,angles⟩ :=
    actual_seam_dipole pl signedEs f g ne u i s hf hg shared
  have wrap := common_literal_angles pl f g u ne i s hf hg st pull
  exact ⟨rest,out,nd,gone,pull,steps,sig,eul,angles,wrap⟩

#print axioms actual_literal_removal
end AK3.SSeven.FreeCap.LiteralMirror
