import CoeffLedger

namespace AK3.SSeven.FreeCap.Incidence
open Equiv Switch SewnCount BandDeletion BandOverlay CapSchedule CoeffErasure
variable {D : Type} [DecidableEq D] [Finite D]

omit [Finite D] in
theorem band_sq (es : List (D×D)) (nd : (used es).Nodup) :
    bandPerm es*bandPerm es=1 := Equiv.ext (band_invol es nd)

omit [Finite D] in
theorem dual_gap (p : Perm D) (es : List (D×D)) (nd : (used es).Nodup) :
    gap (faces p es) es=gap p es := by
  have h : faces (faces p es) es=p := by simp [faces,mul_assoc,band_sq es nd]
  have h' : comp (faces p es) es=comp p es := component_twist p es (band_sq es nd)
  unfold gap
  rw [h,h']
  unfold deficit
  omega

omit [Finite D] in
theorem dual_delete_face (p : Perm D) (a b : List (D×D)) (nd : (used (a++b)).Nodup) :
    faces (faces p (a++b)) b=faces p a := by
  rw [used_append] at nd
  have ndB := (List.nodup_append.mp nd).2.1
  simp only [faces,band_append,mul_assoc,band_sq b ndB,mul_one]

/-- In a zero-defect band graph the boundary count of one part of a band
partition is the number of primal components of that part plus the number
of dual components of its complement, less the original component count. -/
theorem partition_boundary_count (p : Perm D) (a b : List (D×D))
    (nd : (used (a++b)).Nodup) (z : gap p (a++b)=0) :
    Nat.card (Orbits (faces p a)) + Nat.card (Quotient (comp p (a++b))) =
      Nat.card (Quotient (comp p a)) +
        Nat.card (Quotient (comp (faces p (a++b)) b)) := by
  have ha := erase_zero p (List.sublist_append_left a b) nd z
  have dz := (dual_gap p (a++b) nd).trans z
  have hb := erase_zero (faces p (a++b)) (List.sublist_append_right a b) nd dz
  unfold gap deficit at *
  rw [dual_delete_face p a b nd] at hb
  rw [List.length_append] at z
  omega

#print axioms dual_gap
#print axioms partition_boundary_count
end AK3.SSeven.FreeCap.Incidence
