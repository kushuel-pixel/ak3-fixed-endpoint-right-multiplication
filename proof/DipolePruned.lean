import DipoleSurgery
import EulerTransfer

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands SlotPrune
variable {D : Type} [Finite D] [DecidableEq D]

abbrev Outside (boxes : List (List D×List D)) := {d : D // d∉nested boxes}

omit [Finite D] in
theorem outside_mate {es : List (D×D)} {boxes : List (List D×List D)}
    (deleted : ∀ d∈nested boxes, d∉used es) (x : Outside boxes) :
    bandPerm es x.val∉nested boxes := by
  intro mem
  have h := unused_band es _ (deleted _ mem)
  have eq := (bandPerm es).injective h
  exact x.property (eq ▸ mem)

noncomputable def outsideMate {es : List (D×D)} {boxes : List (List D×List D)}
    (nd : (used es).Nodup) (deleted : ∀ d∈nested boxes, d∉used es) :
    Perm (Outside boxes) where
  toFun x := ⟨bandPerm es x.val,outside_mate deleted x⟩
  invFun x := ⟨bandPerm es x.val,outside_mate deleted x⟩
  left_inv x := Subtype.ext (congrArg (fun p : Perm D => p x.val) (matching_square nd))
  right_inv x := Subtype.ext (congrArg (fun p : Perm D => p x.val) (matching_square nd))

theorem original_outside_rotation (ext : Perm D) (boxes : List (List D×List D))
    (fix : ∀ d∈nested boxes, ext d=d) (x : Outside boxes) :
    (prune (ext*pairedRotation boxes) (· ∉ nested boxes) x).val=ext x.val := by
  let p := ext*pairedRotation boxes
  have step : p x.val = ext x.val := by
    change ext (pairedRotation boxes x.val) = _
    rw [paired_fixed _ _ x.property]
  have out : ext x.val∉nested boxes := by
    intro hm
    have e := ext.injective (fix _ hm)
    exact x.property (e ▸ hm)
  have r : First p (· ∉ nested boxes) x.val 1 := by
    refine ⟨by decide,?_,fun j jp jn => by omega⟩
    rw [pow_one,step]
    exact out
  have e := first_length_unique (· ∉ nested boxes) (len_spec p _ x) r
  rw [prune_spec,e,pow_one,step]

/-- Once the splices have removed the paired ends of both original
faces, prune all their old slots. The sealed Euler statement is on
the surviving slots and the surviving matching, not on the auxiliary
padded rotation. -/
theorem remove_empty_packets (ext : Perm D) (boxes : List (List D×List D)) (es : List (D×D))
    (nd : (used es).Nodup) (deleted : ∀ d∈nested boxes, d∉used es)
    (z : gap (ext*pairedRotation boxes) es=0) :
    let p := prune (ext*pairedRotation boxes) (· ∉ nested boxes)
    let a := outsideMate nd deleted
    deficit (Nat.card (Orbits p)) es.length
      (Nat.card (Orbits (p*a))) (Nat.card (Mix p a))=0 := by
  let q := ext*pairedRotation boxes
  have fixed (d : D) (h : ¬ d∉nested boxes) : bandPerm es d=d :=
    unused_band _ _ (deleted d (not_not.mp h))
  have r := prune_euler q (bandPerm es) (· ∉ nested boxes) (outsideMate nd deleted)
    (fun _ => rfl) fixed es.length
  rw [←Nat.card_congr (bandMix q es nd)] at r
  exact r.trans z

#print axioms original_outside_rotation
#print axioms remove_empty_packets
end AK3.SSeven.FreeCap.Dipole
