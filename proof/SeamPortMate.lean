import SeamSigned

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Surgery Scaffold
open Anchored (stable)

structure InnerMatch (ds : List Cell) where
  mate : Perm (Place ds)
  law : ∀ i, Anchored.read (mate i)=reflected (Anchored.read i)

noncomputable def fromStage {ds : List Cell} {es : BandList ds} (s : Stage ds [] es)
    (sg : Signed (exactLabel ds) es) : InnerMatch ds where
  mate := (includeInner ds).trans ((finalMate s).trans (includeInner ds).symm)
  law := by
    intro i
    let j := (includeInner ds).symm (finalMate s (includeInner ds i))
    have m : (Sum.inr j : Augmented ds) = bandPerm es (.inr i) := by
      exact congrArg Subtype.val ((includeInner ds).apply_symm_apply (finalMate s (includeInner ds i)))
    change Anchored.read j = reflected (Anchored.read i)
    change exactLabel ds (.inr j) = reflected (exactLabel ds (.inr i))
    rw [m]
    exact sg _ (s.inner_live i)

theorem mate_keeps_stable {ds : List Cell} (h : InnerMatch ds) (p : Place ds) :
    stable (h.mate p) ↔ stable p := by
  simp only [stable,h.law,reflected]

theorem mate_residue {ds : List Cell} (h : InnerMatch ds) (p : Place ds) :
    CoeffErasure.residue (Anchored.read (h.mate p)) = -CoeffErasure.residue (Anchored.read p) := by
  rw [h.law]
  cases hp : (Anchored.read p).2 <;> simp [reflected,CoeffErasure.residue,hp]

#print axioms fromStage
end AK3.SSeven.FreeCap.Seam
