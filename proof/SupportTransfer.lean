import SurvivingSlots

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule ScaffoldBands
variable {D : Type} [DecidableEq D]

theorem splice_preserves_other_ports {rot : Perm D} {es next : List (D×D)} {a b d : D}
    (op : Spliced rot a b es next) (ha : d≠a) (hb : d≠b) :
    d∈used next ↔ d∈used es := by
  cases op with
  | paired p =>
    rw [p.used_exact.mem_iff]
    simp [ha,hb]
  | @distinct x y tail rest ne p q =>
    have h := p.used_exact.trans ((q.used_exact.cons y).cons b)
    rw [(used_pair_end rest x y).mem_iff,h.mem_iff]
    simp only [List.mem_cons,ha,hb,false_or]
    tauto

theorem splice_subset_ports {rot : Perm D} {es next : List (D×D)} {a b d : D}
    (op : Spliced rot a b es next) (m : d∈used next) : d∈used es := by
  cases op with
  | paired p =>
    exact p.used_exact.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
  | @distinct x y tail rest ne p q =>
    have h := p.used_exact.trans ((q.used_exact.cons y).cons b)
    rw [(used_pair_end rest x y).mem_iff] at m
    rw [h.mem_iff]
    simp only [List.mem_cons] at m ⊢
    tauto

theorem suppression_preserves_other_ports {rot : Perm D} {es out todo : List (D×D)}
    (steps : Suppression rot todo es out) (d : D) (notDone : d∉used todo) :
    d∈used out ↔ d∈used es := by
  induction steps with
  | done => rfl
  | @step a b todo old next last op trace ih =>
    change d∉a::b::used todo at notDone
    have a' : d≠a := fun e => notDone (List.mem_cons.mpr (.inl e))
    have b' : d≠b := fun e => notDone (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl e)))
    have t : d∉used todo := fun e => notDone (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
    exact (ih t).trans (splice_preserves_other_ports op a' b')

theorem suppression_subset_ports {rot : Perm D} {es out todo : List (D×D)}
    (steps : Suppression rot todo es out) (d : D) :
    d∈used out → d∈used es := by
  induction steps with
  | done => exact id
  | step op _ ih =>
    intro m
    exact splice_subset_ports op (ih m)

theorem tasks_in_removed {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (d : Augmented ds) (hd : d∈used (literalPairs f g u)) :
    d∈nested (boxesOf f g u) := by
  obtain ⟨ls,rs⟩ := literal_columns f g u opp
  rw [(used_columns _).mem_iff,ls,←List.reverse_reverse ((literalPairs f g u).map Prod.fst),rs] at hd
  simp only [List.mem_append,List.mem_reverse] at hd
  rw [exact_removed_support f g u opp non]
  exact hd.elim
    (fun m => .inr (cut_in_clock g _ (List.mem_append_left _ m)))
    (fun m => .inl (cut_in_clock f _ (List.mem_append_left _ m)))

open BandDeletion in
/-- Ports outside the removed rows have exactly the same active
support after the surgery. This includes the exceptional face
and excludes all the auxiliary exterior slots. -/
theorem actual_support_preserved {ds : List Cell} {es rest out : BandList ds}
    (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[])
    (pull : Pull (duel ds) es (sideF f u) (sideG f g u) rest)
    (trace : Suppression (surgeryRotation f g u) (literalPairs f g u) rest out)
    (d : Outside (boxesOf f g u)) :
    d.val∈used out ↔ d.val∈used es := by
  have h := suppression_preserves_other_ports trace d.val
    (fun m => d.property (tasks_in_removed f g u opp non d.val m))
  have x : d.val≠sideF f u := by
    intro z
    apply d.property
    rw [exact_removed_support f g u opp non,z]
    exact .inl ((clock_mem f _).mpr ⟨u,rfl⟩)
  have y : d.val≠sideG f g u := by
    intro z
    apply d.property
    rw [exact_removed_support f g u opp non,z]
    exact .inr ((clock_mem g _).mpr ⟨reverseSlot f g u,rfl⟩)
  rw [h,pull.used_exact.mem_iff]
  simp [x,y]

#print axioms suppression_preserves_other_ports
#print axioms actual_support_preserved
end AK3.SSeven.FreeCap.ReducedPreparation
