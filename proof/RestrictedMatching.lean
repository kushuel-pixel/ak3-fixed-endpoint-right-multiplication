import SurvivingRows

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule Switch SlotPrune Surgery

theorem outside_inverse_labels {ds : List Cell} {out : BandList ds} {boxes : List (List (Augmented ds)×List (Augmented ds))}
    (nd : (used out).Nodup) (gone : ∀ d∈nested boxes, d∉used out)
    (sig : Signed (exactLabel ds) out) (x : Outside boxes) (active : x.val∈used out) :
    exactLabel ds (outsideMate nd gone x).val=reflected (exactLabel ds x.val) :=
  sig x.val active

/-- The exterior one-letter face remains a real matched face in
the actual output, and its label is unchanged. This statement
does not choose a new charged boundary. -/
theorem surviving_exception_active {ds : List Cell} {es rest out : BandList ds}
    (pl : Stage ds [] es) (f g : FaceId ds) (u : Slot f) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) (hg : Anchored.rowWord g=faceWord i (!s))
    (pulled : Pull (duel ds) es (sideF f u) (sideG f g u) rest)
    (trace : Suppression (surgeryRotation f g u) (literalPairs f g u) rest out) :
    let x := putBackException f g u i s hf hg
    x.val∈used out ∧ exactLabel ds x.val=c := by
  let x := putBackException f g u i s hf hg
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  have non := actual_tasks_nonempty f g u i s hf hg
  exact ⟨(actual_support_preserved f g u opp non pulled trace x).mpr
    (pl.inner_live (start (Anchored.exceptionRow ds))),
    surviving_exception_letter f g u i s hf hg⟩

#print axioms outside_inverse_labels
#print axioms surviving_exception_active
end AK3.SSeven.FreeCap.ReducedPreparation
