import ComponentBalance

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv SewnCount Switch BandDeletion BandOverlay ScaffoldBands CapSchedule Surgery
variable {D : Type} [Finite D] [DecidableEq D]

def bandMix (p : Perm D) (tr : List (D×D)) (nd : (used tr).Nodup) :
    Quotient (comp p tr) ≃ Mix p (bandPerm tr) where
  toFun := Quotient.lift (mrep p (bandPerm tr)) (by
    intro a b e
    apply closure_respects _ e
    intro a b h
    rcases h with rfl|m
    · exact Quot.sound (.inl ⟨1,by simp⟩)
    · exact Quot.sound (.inr (partners tr nd a b m).1))
  invFun := Quot.lift (cls p tr) (by
    intro a b q
    rcases q with q|rfl
    · exact same_from_step (cls_rot p tr) q
    · exact (cls_product p tr tr (fun _ h => h) a).symm)
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun _ => rfl)

omit [DecidableEq D] in
theorem prune_euler (p A : Perm D) (K : D → Prop)
    (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
    (fixed : ∀ x, ¬K x → A x=x) (edges : Nat) :
    deficit (Nat.card (Orbits (prune p K))) edges
      (Nat.card (Orbits (prune p K * ak))) (Nat.card (Mix (prune p K) ak)) =
    deficit (Nat.card (Orbits p)) edges (Nat.card (Orbits (p*A))) (Nat.card (Mix p A)) := by
  have cv := orbit_card_split p K
  have cf := orbit_card_split (p*A) K
  have cc := comp_card_split p A K ak lifted fixed
  rw [prune_face p A K ak lifted fixed,←lost_card_same p K A fixed] at cf
  unfold deficit
  rw [cv,cf,cc]
  omega

omit [Finite D] [DecidableEq D] in
theorem actual_prune_gap (ds : List Cell) {tr : List (Boundary ds×Boundary ds)}
    (all : (used tr).Perm (perimeter ds)) :
    deficit (Nat.card (Orbits (prune (verticesRotation ds) (extra ds)))) tr.length
      (Nat.card (Orbits (prune (verticesRotation ds) (extra ds) * mateOnPorts ds tr)))
      (Nat.card (Mix (prune (verticesRotation ds) (extra ds)) (mateOnPorts ds tr))) =
    gap (verticesRotation ds) (bandPorts tr) := by
  let p := verticesRotation ds
  let a := bandPerm (bandPorts tr : List (Augmented ds×Augmented ds))
  have fixed : ∀ d, ¬ extra ds d → a d=d := by
    intro d hd
    dsimp [a]
    rw [exact_retained_mates ds all]
    exact fixed_away ds _ _ hd
  have lift : ∀ x, (mateOnPorts ds tr x).val=a x.val := by
    intro x
    obtain ⟨j,rfl⟩ := (portEquiv ds).surjective x
    simp only [mateOnPorts,Equiv.trans_apply,Equiv.symm_apply_apply,portEquiv_val,a,
      exact_retained_mates ds all,aug_port]
  have nd : (used (bandPorts tr : List (Augmented ds×Augmented ds))).Nodup :=
    (List.nodup_append.mp (show (used (baseBands ds) ++ used (bandPorts tr)).Nodup from
      used_append _ _ ▸ augmented_distinct ds all)).2.1
  have cc := Nat.card_congr (bandMix p (bandPorts tr) nd)
  have e := prune_euler p a (extra ds) (mateOnPorts ds tr) lift fixed tr.length
  rw [←cc] at e
  simpa only [gap,faces,bandPorts,List.length_map,p,a] using e

theorem collapse_pruned_zero (h : yQ=1) :
    ∃ (ds : List Cell) (tr : List (Boundary ds×Boundary ds)),
      (used tr).Perm (perimeter ds) ∧
      deficit (Nat.card (Orbits (prune (verticesRotation ds) (extra ds)))) tr.length
        (Nat.card (Orbits (prune (verticesRotation ds) (extra ds) * mateOnPorts ds tr)))
        (Nat.card (Mix (prune (verticesRotation ds) (extra ds)) (mateOnPorts ds tr)))=0 := by
  obtain ⟨ds,p,tr,_,all,z⟩ := BaseZero.collapse_seam_zero h
  exact ⟨ds,tr,all,(actual_prune_gap ds (tr:=tr) all).trans z⟩

#print axioms prune_euler
#print axioms actual_prune_gap
#print axioms collapse_pruned_zero
end AK3.SSeven.FreeCap.SlotPrune
