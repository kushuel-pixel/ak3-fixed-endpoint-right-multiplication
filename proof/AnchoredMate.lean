import LiteralCorners
import SewnLedger
import SlotFaces

namespace AK3.SSeven.FreeCap.Anchored
open Equiv SewnCount Vertex Scaffold Surgery SlotPrune CoeffErasure

def read {ds : List Cell} (p : Place ds) : Letter := (fromPlace ds p).val.letter

def stable {ds : List Cell} (p : Place ds) : Prop := (read p).1=1

theorem read_mate {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds) :
    read (opposite h p) = reflected (read p) := by
  change ((placeEquiv ds) (opposite h p)).val.letter = _
  simp only [opposite,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact inner_sewn_read h (placeEquiv ds p)

theorem stable_mate {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds) :
    stable (opposite h p) ↔ stable p := by
  simp only [stable,read_mate,reflected]

noncomputable def keptMate {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) : Perm (Subtype (@stable ds)) where
  toFun p := ⟨opposite h p.val,(stable_mate h p.val).mpr p.property⟩
  invFun p := ⟨opposite h p.val,(stable_mate h p.val).mpr p.property⟩
  left_inv p := Subtype.ext (opposite_twice h p.val)
  right_inv p := Subtype.ext (opposite_twice h p.val)

noncomputable def activeMate {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) : Perm (Place ds) := by
  classical
  let f : Place ds → Place ds := fun p => if stable p then opposite h p else p
  have inv : Function.Involutive f := by
    intro p
    by_cases hp : stable p
    · simp [f,hp,(stable_mate h p).mpr hp,opposite_twice]
    · simp [f,hp]
  exact ⟨f,f,inv,inv⟩

open scoped Classical in
theorem active_apply {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds) :
    activeMate h p = (if stable p then opposite h p else p) := by
  classical
  rfl

/-- On the original relator-face slots, erase coefficient edges in the
dual by fixing their endpoints. The resulting walk agrees exactly with
following a sewn stable mate and then running around its original face
to the next stable slot. -/
theorem sewn_stable_return {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    prune (faceForward ds * activeMate h) stable =
      prune (faceForward ds) stable * keptMate h := by
  have : Finite (Place ds) := Finite.of_equiv _ (placeEquiv ds).symm
  apply prune_face
  · intro x
    simp [active_apply,x.property,keptMate]
  · intro x nx
    simp [active_apply,nx]

#print axioms read_mate
#print axioms sewn_stable_return
end AK3.SSeven.FreeCap.Anchored
