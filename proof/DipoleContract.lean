import DipoleEuler

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [Finite D] [DecidableEq D]

/-- Contract the common band of two different vertices (dual relator
faces). Keep the two old slots temporarily, now without bands. -/
theorem contract_zero (p : Perm D) (es : List (D×D)) (a b : D) (ab : a≠b)
    (sep : ¬ p.SameCycle a b) (nd : (used (es++[(a,b)])).Nodup)
    (z : gap p (es++[(a,b)])=0) :
    gap (twist p a b) es=0 := by
  let q := twist p a b
  have join : q.SameCycle a b := (switch_toggle ab).mpr sep
  have cc : comp q es = comp p (es++[(a,b)]) := by
    rw [←comp_join_after_switch p es a b]
    exact (comp_append_same q es a b (Quotient.exact (same_from_step (cls_rot q es) join))).symm
  have vv := card_merge ab sep
  have prod := band_perm_order (List.perm_append_comm (l₁ := es) (l₂ := [(a,b)])) nd
  rw [band_snoc] at prod
  change bandPerm es * swap a b = swap a b * bandPerm es at prod
  have ff : faces q es = faces p (es++[(a,b)]) := by
    simp only [q,faces,twist,band_snoc,mul_assoc]
    rw [prod]
  unfold gap deficit at z ⊢
  change Nat.card (Orbits q)+1=Nat.card (Orbits p) at vv
  change 2 * (Nat.card (Quotient (comp q es)) : Int) + es.length -
    Nat.card (Orbits q) - Nat.card (Orbits (faces q es)) = 0
  rw [cc,ff]
  simp only [List.length_append,List.length_singleton] at z
  omega

#print axioms contract_zero
end AK3.SSeven.FreeCap.Dipole
