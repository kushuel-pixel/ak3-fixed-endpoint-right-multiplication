import ComponentDelete

namespace AK3.SSeven.FreeCap.BandDeletion
open Equiv Switch SewnCount BandOverlay CapSchedule
variable {D : Type} [DecidableEq D] [Finite D]

noncomputable def gap (rot : Perm D) (tr : List (D×D)) : Int :=
  deficit (Nat.card (Orbits rot)) tr.length
    (Nat.card (Orbits (faces rot tr))) (Nat.card (Quotient (comp rot tr)))

theorem gap_empty (rot : Perm D) : gap rot []=0 := by
  have f : faces rot []=rot := by simp [faces,bandPerm]
  simp [gap,f,Nat.card_congr (comp_empty rot),deficit]
  omega

open scoped Classical in
theorem gap_snoc (rot : Perm D) (tr : List (D×D)) (a b : D) (ab : a≠b) :
    gap rot (tr++[(a,b)]) =
      gap rot tr + (if (comp rot tr).r a b ∧ ¬ (faces rot tr).SameCycle a b then 2 else 0) := by
  have e := band_deficit (faces rot tr) (comp rot tr) a b ab
    (face_within rot tr) (Nat.card (Orbits rot)) tr.length
  simpa only [gap,List.length_append,List.length_singleton,faces_snoc,
    Nat.card_congr (comp_snoc rot tr a b)] using e

theorem gap_nonnegative (rot : Perm D) (tr : List (D×D))
    (proper : ∀ e ∈ tr, e.1≠e.2) : 0≤gap rot tr := by
  classical
  induction tr using List.reverseRecOn with
  | nil => rw [gap_empty]
  | append_singleton tr e ih =>
    have prior := ih (fun p h => proper p (List.mem_append_left _ h))
    have ne := proper e (by simp)
    obtain ⟨a,b⟩ := e
    rw [gap_snoc rot tr a b ne]
    split <;> omega

/-- With fixed vertex slots (including any now-isolated vertex), deleting
one last band cannot spoil a vanishing Euler deficit. -/
theorem delete_last_zero (rot : Perm D) (tr : List (D×D)) (a b : D)
    (proper : ∀ e ∈ tr++[(a,b)], e.1≠e.2)
    (h : gap rot (tr++[(a,b)])=0) : gap rot tr=0 := by
  classical
  have ne := proper (a,b) (by simp)
  have ge := gap_nonnegative rot tr (fun p m => proper p (List.mem_append_left _ m))
  rw [gap_snoc rot tr a b ne] at h
  split at h <;> omega

#print axioms gap_snoc
#print axioms gap_nonnegative
#print axioms delete_last_zero
end AK3.SSeven.FreeCap.BandDeletion
