import BoundaryCharges

namespace AK3.SSeven.FreeCap.Incidence
open Equiv SewnCount BandDeletion BandOverlay CapSchedule CoeffErasure FaceRegions ComponentCensus ScaffoldBands Surgery

abbrev StableSides (ds : List Cell) (tr : List (BPair ds)) :=
  (bandPorts (keepStable ds tr) : List (Augmented ds×Augmented ds))

theorem exact_partition_list (ds : List Cell) (tr : List (BPair ds)) :
    (baseBands ds ++ bandPorts tr).Perm (StableSides ds tr ++ deleted ds tr) := by
  have pp := (perm_filters (fun e : BPair ds => coeff (readOuter ds e.1)) tr).map
    (fun (a,b) => (port a,port b) : BPair ds → Augmented ds×Augmented ds)
  change (bandPorts tr : List (Augmented ds×Augmented ds)).Perm
    (bandPorts (keepStable ds tr ++ dropCoeff ds tr)) at pp
  rw [bandPorts_append] at pp
  exact (pp.append_left _).trans (by
    simpa only [deleted,List.append_assoc] using
      Scaffold.perm_swap (baseBands ds) (StableSides ds tr) (bandPorts (dropCoeff ds tr)))

theorem full_comp_one (ds : List Cell) (tr : List (BPair ds)) :
    Nat.card (Quotient (comp (verticesRotation ds) (baseBands ds ++ bandPorts tr)))=1 := by
  let p := verticesRotation ds
  let k := baseBands ds
  let f := k++bandPorts tr
  have one : ∀ x y, (comp p f).r x y := by
    intro x y
    let j : Boundary ds := ⟨0,BaseZero.outer_pos ds⟩
    have a := augmented_base_connected ds j x
    have b := augmented_base_connected ds j y
    have c : (comp p k).r x y := (comp p k).iseqv.trans a ((comp p k).iseqv.symm b)
    have inc (x y : Augmented ds) (h : link p k x y) : link p f x y :=
      h.imp id (List.mem_append_left _)
    exact Relation.EqvGen.mono inc x y c
  let e : Quotient (comp p f) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => cls p f (port (⟨0,BaseZero.outer_pos ds⟩ : Boundary ds))
      left_inv := fun q => Quotient.inductionOn q (fun _ => Quotient.sound (one _ _))
      right_inv := fun _ => Subsingleton.elim _ _ }
  rw [Nat.card_congr e,Nat.card_fin]

theorem incidence_boundary_count (ds : List Cell) {tr : List (BPair ds)}
    {q : Perm (Boundary ds)}
    (safe : Safe (readOuter ds) (perimeter ds).formPerm q tr)
    (all : (used tr).Perm (perimeter ds)) :
    Nat.card (LocalBoundary ds tr) + 1 =
      Nat.card (Components (verticesRotation ds) (StableSides ds tr)) +
      Nat.card (GlobalRegion ds tr) := by
  have nd := augmented_distinct ds all
  have p := exact_partition_list ds tr
  have n := (used_perm p).nodup_iff.mp nd
  have z : gap (verticesRotation ds) (StableSides ds tr ++ deleted ds tr)=0 := by
    have h := append_safe (verticesRotation ds)
      (trace_lift (faceForward ds) _ (fun i => (fromPlace ds i).val.letter) safe)
      (baseBands ds) (base_faces ds)
    exact (gap_perm _ p nd).symm.trans (h.trans (BaseZero.base_zero ds))
  have h := partition_boundary_count (verticesRotation ds) (StableSides ds tr) (deleted ds tr) n z
  have fc : faces (verticesRotation ds) (StableSides ds tr ++ deleted ds tr)=fullFaces ds tr := by
    unfold faces
    rw [←band_perm_order p nd]
    exact (total_faces ds tr all).symm
  rw [←comp_perm _ p,full_comp_one,fc] at h
  exact h

#print axioms full_comp_one
#print axioms incidence_boundary_count
end AK3.SSeven.FreeCap.Incidence
