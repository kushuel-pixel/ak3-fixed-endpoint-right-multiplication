import FaceReading

namespace AK3.SSeven.FreeCap.CoeffErasure
open Equiv BandOverlay BandDeletion CapSchedule Surgery ScaffoldBands SlotPrune FaceRegions

abbrev BPair (ds : List Cell) := Boundary ds × Boundary ds
def coeff (a : Letter) : Bool := decide (a.1=0)
def dropCoeff (ds : List Cell) (tr : List (BPair ds)) : List (BPair ds) :=
  tr.filter (fun e => coeff (readOuter ds e.1))
def keepStable (ds : List Cell) (tr : List (BPair ds)) : List (BPair ds) :=
  tr.filter (fun e => !(coeff (readOuter ds e.1)))

theorem safe_labels {D : Type} [DecidableEq D] {label : D → Letter}
    {p q : Perm D} {tr : List (D×D)} (h : Safe label p q tr) :
    ∀ e ∈ tr, inverse (label e.1) (label e.2) := by
  induction h with
  | done => simp
  | attach _ _ hz _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact hz
    · exact ih e m

theorem coeff_both_ends (ds : List Cell) {tr : List (BPair ds)} {p q : Perm (Boundary ds)}
    (h : Safe (readOuter ds) p q tr) {e : BPair ds} (mem : e ∈ dropCoeff ds tr) :
    (readOuter ds e.1).1=0 ∧ (readOuter ds e.2).1=0 ∧
    (readOuter ds e.2).2=(!(readOuter ds e.1).2) := by
  obtain ⟨m,hc⟩ := List.mem_filter.mp mem
  have hv : (readOuter ds e.1).1=0 := of_decide_eq_true hc
  have e' := safe_labels h e m
  rw [e',hv]
  exact ⟨rfl,rfl,rfl⟩

theorem stable_sublist (ds : List Cell) (tr : List (BPair ds)) :
    (bandPorts (keepStable ds tr) : List (Augmented ds×Augmented ds)).Sublist (bandPorts tr) :=
  (List.filter_sublist).map _

/-- Coefficient bands may be removed in addition to the old scaffold
bands, without changing the verified zero deficit on the fixed slots. -/
theorem stable_gap (ds : List Cell) {tr : List (BPair ds)}
    (all : (used tr).Perm (perimeter ds))
    (z : gap (verticesRotation ds) (bandPorts tr)=0) :
    gap (verticesRotation ds) (bandPorts (keepStable ds tr))=0 := by
  have n := (List.nodup_append.mp (show (used (baseBands ds) ++ used (bandPorts tr)).Nodup from
    used_append _ _ ▸ augmented_distinct ds all)).2.1
  exact erase_zero _ (stable_sublist ds tr) n z

#print axioms coeff_both_ends
#print axioms stable_gap
end AK3.SSeven.FreeCap.CoeffErasure
