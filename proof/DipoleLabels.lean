import DipoleBothGaps

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands Surgery
variable {D : Type} [DecidableEq D]

/-- Every non-common side of a labeled mirror pair is suppressed by
joining inverse-labeled ends. Therefore the final actual matching
still glues only inverse labels; this includes self-paired packets. -/
theorem suppression_signed (lab : D → Letter) {p : Perm D}
    {todo es out : List (D×D)} (h : Suppression p todo es out)
    (nd : (used es).Nodup) (sig : Signed lab es)
    (paired : ∀ e∈todo, lab e.2=reflected (lab e.1)) :
    Signed lab out := by
  induction h with
  | done => exact sig
  | @step a b todo old nex fin sp trace ih =>
    have nd' : (used nex).Nodup := by
      cases sp with
      | paired f =>
        exact (List.nodup_cons.mp (List.nodup_cons.mp
          (f.used_exact.nodup_iff.mp nd)).2).2
      | @distinct x y tail rest ne f g =>
        have all := (f.used_exact.trans ((g.used_exact.cons y).cons b)).nodup_iff.mp nd
        have nb := List.nodup_cons.mp all
        have ny := List.nodup_cons.mp nb.2
        have na := List.nodup_cons.mp ny.2
        have nx := List.nodup_cons.mp na.2
        have xy : x≠y := fun h => ny.1 (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h.symm)))
        apply (used_pair_end rest x y).nodup_iff.mpr
        exact List.nodup_cons.mpr ⟨by simp [xy,nx.1],
          List.nodup_cons.mpr ⟨fun h => ny.1
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),nx.2⟩⟩
    exact ih nd' (spliced_sign sp nd nd' sig (paired (a,b) List.mem_cons_self))
      (fun e he => paired e (List.mem_cons_of_mem _ he))

#print axioms suppression_signed
end AK3.SSeven.FreeCap.Dipole
