import ActualTree

namespace AK3.SSeven.FreeCap.Incidence
open Equiv SewnCount BandDeletion BandOverlay CapSchedule Surgery CoeffErasure

open AK3.SSeven.FreeCap.Region (chargeAt projectCharges charge_append)
variable {X Y A : Type} [Fintype X] [AddCommGroup A]

open scoped Classical in
theorem sum_charge_map [DecidableEq Y] (f : X → Y) (r : Y) (events : List (X×A)) :
    (∑ x : X, if f x=r then chargeAt x events else 0) =
      chargeAt r (projectCharges f events) := by
  classical
  induction events with
  | nil => simp [chargeAt,projectCharges]
  | cons e es ih =>
    obtain ⟨x,a⟩ := e
    have hd (y : X) :
        chargeAt y ((x,a)::es) = (if x=y then a else 0) + chargeAt y es := rfl
    have hp : chargeAt r (projectCharges f ((x,a)::es)) =
        (if f x=r then a else 0)+chargeAt r (projectCharges f es) := by
      by_cases h : f x=r <;> simp [chargeAt,projectCharges,h]
    rw [hp]
    simp only [hd,ite_add_zero,Finset.sum_add_distrib,ih]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ h
      simp [h.symm]
    · simp

open scoped Classical in
theorem actual_boundary_census (ds : List Cell) {tr : List (BPair ds)}
    {q : Perm (Boundary ds)}
    (safe : Safe (readOuter ds) (perimeter ds).formPerm q tr)
    (all : (used tr).Perm (perimeter ds)) [Fintype (LocalBoundary ds tr)]
    (r : GlobalRegion ds tr) :
    (∑ b : LocalBoundary ds tr,
      if boundaryToRegion ds tr all b=r then chargeAt b (boundaryEvents ds tr) else 0) =
      if r=markedRegion ds tr then (1:ZMod 5) else 0 :=
  (sum_charge_map (boundaryToRegion ds tr all) r (boundaryEvents ds tr)).trans
    (region_charge_from_boundaries ds safe all r)

#print axioms sum_charge_map
#print axioms actual_boundary_census
end AK3.SSeven.FreeCap.Incidence
