import DeletedQuotient
import RegionCharges

namespace AK3.SSeven.FreeCap.CoeffErasure
open Equiv BandOverlay BandDeletion CapSchedule Surgery ScaffoldBands SlotPrune FaceRegions ComponentCensus
open AK3.SSeven.FreeCap.Region (chargeAt charge_append charge_cancel)

abbrev GlobalRegion (ds : List Cell) (tr : List (BPair ds)) :=
  Components (fullFaces ds tr) (deleted ds tr)

noncomputable def enlarge (ds : List Cell) (tr : List (BPair ds)) :
    FullRegions ds tr → GlobalRegion ds tr :=
  Quot.lift (cls (fullFaces ds tr) (deleted ds tr)) (by
    intro x y h
    rcases h with h|rfl
    · exact Switch.same_from_step (cls_rot _ _) h
    · have res := cls_product (fullFaces ds tr) (deleted ds tr) (baseBands ds)
        (fun _ h => List.mem_append_left _ h) x
      rw [base_band_perm] at res
      exact res.symm)

def residue : Letter → ZMod 5 := fun a => if a.2 then 1 else -1

theorem residue_inverse {a b : Letter} (h : inverse a b) : residue b = -residue a := by
  rw [h]
  cases e : a.2 <;> simp [residue,e]

noncomputable def coefficientEvents (ds : List Cell) (tr : List (BPair ds)) :
    List (GlobalRegion ds tr × ZMod 5) :=
  (dropCoeff ds tr).flatMap fun e =>
    [(cls (fullFaces ds tr) (deleted ds tr) (port e.1),residue (readOuter ds e.1)),
     (cls (fullFaces ds tr) (deleted ds tr) (port e.2),residue (readOuter ds e.2))]

theorem coeff_edge_region (ds : List Cell) (tr : List (BPair ds)) (e : BPair ds)
    (m : e∈dropCoeff ds tr) :
    cls (fullFaces ds tr) (deleted ds tr) (port e.1) =
      cls (fullFaces ds tr) (deleted ds tr) (port e.2) := by
  apply cls_band
  apply List.mem_append_right
  exact List.mem_map_of_mem m

/-- Opposite residues from each erased coefficient band cancel inside the
actual shared region, not merely after summing across all regions. -/
theorem erased_coefficients_zero (ds : List Cell) {tr : List (BPair ds)}
    {p q : Perm (Boundary ds)} (safe : Safe (readOuter ds) p q tr)
    (r : GlobalRegion ds tr) : chargeAt r (coefficientEvents ds tr)=0 := by
  let f (u : BPair ds) : List (GlobalRegion ds tr × ZMod 5) :=
    [(cls (fullFaces ds tr) (deleted ds tr) (port u.1),residue (readOuter ds u.1)),
     (cls (fullFaces ds tr) (deleted ds tr) (port u.2),residue (readOuter ds u.2))]
  have cancel (u : BPair ds) (m : u∈dropCoeff ds tr) : chargeAt r (f u)=0 := by
    have sign := residue_inverse (safe_labels safe u (List.mem_filter.mp m).1)
    dsimp [f]
    rw [sign]
    exact charge_cancel _ _ _ (coeff_edge_region ds tr u m) _
  have fold (t : List (BPair ds)) (h : ∀ u∈t, u∈dropCoeff ds tr) :
      chargeAt r (t.flatMap f)=0 := by
    induction t with
    | nil => simp [chargeAt]
    | cons u t ih =>
      rw [List.flatMap_cons,charge_append,cancel u (h _ (List.mem_cons_self)),
        ih (fun u m => h u (List.mem_cons_of_mem _ m)),zero_add]
  exact fold _ (fun _ h => h)

noncomputable def markedRegion (ds : List Cell) (tr : List (BPair ds)) :
    GlobalRegion ds tr := enlarge ds tr (innerRegion ds tr (exceptionFace ds))

open scoped Classical in
theorem marked_charge_after_erasure (ds : List Cell) {tr : List (BPair ds)}
    {p q : Perm (Boundary ds)} (safe : Safe (readOuter ds) p q tr)
    (r : GlobalRegion ds tr) :
    chargeAt r ([(markedRegion ds tr,1)]++coefficientEvents ds tr) =
      if r=markedRegion ds tr then (1:ZMod 5) else 0 := by
  classical
  rw [charge_append,erased_coefficients_zero ds safe,add_zero]
  by_cases e : r=markedRegion ds tr
  · simp [chargeAt,e]
  · have ne := Ne.symm e
    simp [chargeAt,e,ne]

#print axioms erased_coefficients_zero
#print axioms marked_charge_after_erasure
end AK3.SSeven.FreeCap.CoeffErasure
