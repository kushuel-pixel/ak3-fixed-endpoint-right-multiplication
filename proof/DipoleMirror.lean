import DipoleCanonical

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands SlotPrune
variable {D : Type} [Finite D] [DecidableEq D]

/-- Remove a pair of reversely ordered face cycles. The packet
decomposition and the complete removal schedule are derived, not
assumed. The correspondence of signed corner coefficients remains
explicit so it can be checked on an application's actual relators. -/
theorem remove_reversed_faces {A : Type} [AddCommGroup A] (ext : Perm D) (a b : D)
    (es todo : List (D×D)) (non : todo≠[])
    (ndShape : (todo.map Prod.snd++[a]++(todo.map Prod.fst).reverse++[b]).Nodup)
    (fix : ∀ d∈todo.map Prod.snd++[a]++(todo.map Prod.fst).reverse++[b], ext d=d)
    (ab : a≠b)
    (sep : ¬ (beforeSurgery ext (todo.map Prod.snd) (todo.map Prod.fst).reverse a b).SameCycle a b)
    (nd : (used (es++[(a,b)])).Nodup)
    (z : gap (beforeSurgery ext (todo.map Prod.snd) (todo.map Prod.fst).reverse a b) (es++[(a,b)])=0)
    (todoND : (used todo).Nodup) (live : ∀ d∈used todo, d∈used es)
    (after before : D → A) (matched : ∀ e∈todo, before e.2 = -after e.1) :
    let boxes := mirrorPackets a b todo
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
  let boxes := mirrorPackets a b todo
  have shape := mirror_shape a b todo non
  have m := (used_pair_end es a b).nodup_iff.mp nd
  have aF : a∉used es := fun h => (List.nodup_cons.mp m).1 (List.mem_cons_of_mem _ h)
  have bF : b∉used es := (List.nodup_cons.mp (List.nodup_cons.mp m).2).1
  have cover (d : D) (hm : d∈nested boxes) (live' : d∈used es) : d∈used todo := by
    change d∈nested (mirrorPackets a b todo) at hm
    rw [shape] at hm
    simp only [List.mem_append,List.mem_reverse,List.mem_singleton,List.mem_map] at hm
    rcases hm with ((⟨x,h,e⟩|rfl)|⟨x,h,e⟩)|rfl
    · exact used_mem.mpr ⟨x,h,.inr e.symm⟩
    · exact False.elim (aF live')
    · exact used_mem.mpr ⟨x,h,.inl e.symm⟩
    · exact False.elim (bF live')
  have only (e : D×D) (em : e∈todo) : ∃ B∈boxes,
      [e.1,e.2].Sublist (packet B) ∧ ∀ d∈packet B, d∈used es → d=e.1 ∨ d=e.2 := by
    obtain ⟨B,inB,h,vs⟩ := mirror_entry a b todo e em
    refine ⟨B,inB,h,?_⟩
    intro d dm active
    rcases vs d dm with r|r|rfl|rfl
    · exact .inl r
    · exact .inr r
    · exact False.elim (aF active)
    · exact False.elim (bF active)
  exact remove_two_faces ext _ _ a b es boxes todo shape (shape.symm ▸ ndShape)
    (by rw [shape]; exact fix) (mirror_nonempty a b todo) ab sep nd z todoND live cover only
    after before matched

#print axioms remove_reversed_faces
end AK3.SSeven.FreeCap.Dipole
