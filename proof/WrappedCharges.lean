import CommonWrap
import ActualSeamDipole

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule Dipole Switch BandDeletion

noncomputable abbrev surgeryRotation {ds : List Cell} (f g : FaceId ds) (u : Slot f) : Perm (Augmented ds) :=
  awayRotation f g * pairedRotation (mirrorPackets (sideF f u) (sideG f g u) (literalPairs f g u))

/-- Both wrapped common-side angle pairs are joined and cancel on
the same intermediate graph used by the actual seven-relator
surgery. The coefficient values are read from the literal rows. -/
theorem common_literal_angles {ds : List Cell} {es rest : BandList ds}
    (pl : Stage ds [] es) (f g : FaceId ds) (u : Slot f) (ne : f≠g)
    (i : Sheet) (s : Bool) (hf : Anchored.rowWord f=faceWord i s)
    (hg : Anchored.rowWord g=faceWord i (!s))
    (stable : Anchored.stable ⟨f,u⟩)
    (pulled : Pull (duel ds) es (sideF f u) (sideG f g u) rest) :
    let a := sideF f u
    let b := sideG f g u
    let q := surgeryRotation f g u
    ((faces q rest).SameCycle (duel ds a) b ∧ afterCoeff ds a + beforeCoeff ds b=0) ∧
    ((faces q rest).SameCycle (duel ds b) a ∧ afterCoeff ds b + beforeCoeff ds a=0) := by
  classical
  let a := sideF f u
  let b := sideG f g u
  let q := surgeryRotation f g u
  have nd := (pulled.used_exact.nodup_iff.mp pl.matching)
  have fA : a∉used rest := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have fB : b∉used rest := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  have non := actual_tasks_nonempty f g u i s hf hg
  obtain ⟨one,two⟩ := actual_common_wrap f g u ne opp non rest fA fB
  have sameB : (faces q rest).SameCycle b (duel ds a) := ⟨1,by rw [zpow_one]; exact one⟩
  have sameA : (faces q rest).SameCycle a (duel ds b) := ⟨1,by rw [zpow_one]; exact two⟩
  obtain ⟨_,st,af,be⟩ := actual_mirror_corners f g i s hf hg u stable
  refine ⟨⟨sameB.symm,?_⟩,⟨sameA.symm,?_⟩⟩
  · rw [show afterCoeff ds (sideF f u) = afterMass f u by simp [afterCoeff,stable],
      show beforeCoeff ds (sideG f g u) = beforeMass g (reverseSlot f g u) by simp [beforeCoeff,st],
      af,neg_add_cancel]
  · rw [show afterCoeff ds (sideG f g u) = afterMass g (reverseSlot f g u) by simp [afterCoeff,st],
      show beforeCoeff ds (sideF f u) = beforeMass f u by simp [beforeCoeff,stable],
      be,add_neg_cancel]

#print axioms common_literal_angles
end AK3.SSeven.FreeCap.LiteralMirror
