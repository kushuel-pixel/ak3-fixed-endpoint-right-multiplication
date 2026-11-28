import ReadyReduced

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule Switch SlotPrune BandDeletion
variable {D : Type} [Finite D] [DecidableEq D]

omit [DecidableEq D] in
theorem prune_same_outside (p q : Perm D) (K : D → Prop)
    (stay : ∀ d, K d → K (p d)) (same : ∀ d, K d → p d=q d) :
    prune p K=prune q K := by
  apply Equiv.ext
  intro x
  have hp : First p K x.val 1 := by
    refine ⟨by omega,?_,by omega⟩
    rw [pow_one]
    exact stay _ x.property
  have hq : First q K x.val 1 := by
    refine ⟨by omega,?_,by omega⟩
    rw [pow_one,←same _ x.property]
    exact stay _ x.property
  have ep := first_length_unique K (len_spec p K x) hp
  have eq := first_length_unique K (len_spec q K x) hq
  apply Subtype.ext
  rw [prune_spec,prune_spec,ep,eq,pow_one,pow_one]
  exact same _ x.property

/-- On fixed slots, replacing the removed face packets by isolated
inactive slots gives the same zero Euler deficit as full pruning.
This padded view permits reuse of the exact original slot indices in
the next regional-charge calculation. -/
theorem padded_from_pruned (ext : Perm D) (boxes : List (List D×List D))
    (out : List (D×D)) (nd : (used out).Nodup)
    (fix : ∀ d∈nested boxes, ext d=d)
    (gone : ∀ d∈nested boxes, d∉used out)
    (z : let p := prune (ext*pairedRotation boxes) (· ∉ nested boxes)
         let m := outsideMate nd gone
         deficit (Nat.card (Orbits p)) out.length
           (Nat.card (Orbits (p*m))) (Nat.card (Mix p m))=0) :
    gap ext out=0 := by
  let K : D → Prop := (· ∉ nested boxes)
  let p := ext*pairedRotation boxes
  have stay : ∀ d, K d → K (ext d) := by
    intro d ok h
    have e := ext.injective (fix _ h)
    exact ok (e ▸ h)
  have same : ∀ d, K d → ext d=p d := by
    intro d h
    change ext d=ext (pairedRotation boxes d)
    rw [paired_fixed _ _ h]
  have eq := prune_same_outside ext p K stay same
  let m := outsideMate nd gone
  have fixed (d : D) (del : ¬ K d) : bandPerm out d=d :=
    unused_band _ _ (gone d (not_not.mp del))
  have want := prune_euler ext (bandPerm out) K m (fun _ => rfl) fixed out.length
  rw [←Nat.card_congr (bandMix ext out nd)] at want
  rw [eq] at want
  exact want.symm.trans z

theorem padding_preserves_zero (ext : Perm D) (boxes : List (List D×List D))
    (out : List (D×D)) (nd : (used out).Nodup)
    (fix : ∀ d∈nested boxes, ext d=d)
    (gone : ∀ d∈nested boxes, d∉used out)
    (z : gap (ext*pairedRotation boxes) out=0) :
    gap ext out=0 :=
  padded_from_pruned ext boxes out nd fix gone (remove_empty_packets ext boxes out nd gone z)

#print axioms padded_from_pruned
#print axioms padding_preserves_zero
end AK3.SSeven.FreeCap.ReducedPreparation
