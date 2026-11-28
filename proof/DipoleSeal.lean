import DipolePruned

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands SlotPrune
variable {D : Type} [Finite D] [DecidableEq D]

/-- For a fully specified mirror pair, suppress all of its live sides
and delete its entire two-vertex support. The same execution puts the
indicated opposite corner contributions into common gap orbits.
No assertion is made here about which exact relator slots instantiate
the packet and mirror correspondences. -/
theorem remove_two_faces {A : Type} [AddCommGroup A]
    (ext : Perm D) (l r : List D) (a b : D) (es : List (D×D))
    (boxes : List (List D×List D)) (todo : List (D×D))
    (shape : nested boxes=l++[a]++r++[b])
    (ndShape : (nested boxes).Nodup) (fix : ∀ d∈nested boxes, ext d=d)
    (non : ∀ B∈boxes, B.1≠[] ∧ B.2≠[])
    (ab : a≠b) (sep : ¬ (beforeSurgery ext l r a b).SameCycle a b)
    (nd : (used (es++[(a,b)])).Nodup)
    (z : gap (beforeSurgery ext l r a b) (es++[(a,b)])=0)
    (todoND : (used todo).Nodup) (live : ∀ d∈used todo, d∈used es)
    (cover : ∀ d∈nested boxes, d∈used es → d∈used todo)
    (localPair : ∀ e∈todo, ∃ B∈boxes, [e.1,e.2].Sublist (packet B) ∧
      ∀ d∈packet B, d∈used es → d=e.1 ∨ d=e.2)
    (after before : D → A) (matched : ∀ e∈todo, before e.2 = -after e.1) :
    let q := ext*pairedRotation boxes
    ∃ (out : List (D×D)) (ndOut : (used out).Nodup)
        (deleted : ∀ d∈nested boxes, d∉used out),
      Suppression q todo es out ∧
      (∀ x : Outside boxes, (prune q (· ∉ nested boxes) x).val=ext x.val) ∧
      (let p := prune q (· ∉ nested boxes)
       let m := outsideMate ndOut deleted
       deficit (Nat.card (Orbits p)) out.length
         (Nat.card (Orbits (p*m))) (Nat.card (Mix p m))=0) ∧
      ∀ e∈todo, (faces q es).SameCycle (q e.1) e.2 ∧ after e.1 + before e.2=0 := by
  obtain ⟨out,_,trace,zOut,ndOut,remaining,angles⟩ :=
    dipole_surgery ext l r a b es boxes todo shape ndShape fix non ab sep nd z
      todoND live localPair after before matched
  have gone (d : D) (h : d∈nested boxes) : d∉used out := fun m =>
    ((remaining d).mp m).2 (cover d h ((remaining d).mp m).1)
  exact ⟨out,ndOut,gone,trace,original_outside_rotation ext boxes fix,
    remove_empty_packets ext boxes out ndOut gone zOut,angles⟩

#print axioms remove_two_faces
end AK3.SSeven.FreeCap.Dipole
