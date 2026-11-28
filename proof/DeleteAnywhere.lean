import DeleteEuler

namespace AK3.SSeven.FreeCap.BandDeletion
open Equiv Switch SewnCount BandOverlay CapSchedule
variable {D : Type} [DecidableEq D] [Finite D]

omit [DecidableEq D] [Finite D] in
theorem used_append (tr es : List (D×D)) : used (tr++es)=used tr++used es := by
  simp [used]

omit [DecidableEq D] [Finite D] in
theorem used_perm {tr es : List (D×D)} (p : tr.Perm es) : (used tr).Perm (used es) :=
  p.flatMap_right _

omit [Finite D] in
theorem band_perm_order {tr es : List (D×D)} (p : tr.Perm es)
    (nd : (used tr).Nodup) : bandPerm tr=bandPerm es := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have h : (used _).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    change Equiv.swap a.1 a.2 * bandPerm _ = Equiv.swap a.1 a.2 * bandPerm _
    rw [ih h]
  | swap a b tr =>
    have h : [b.1,b.2,a.1,a.2].Nodup := by
      have k : ([b.1,b.2,a.1,a.2]++used tr).Nodup := nd
      exact (List.nodup_append.mp k).1
    have e := (Equiv.Perm.disjoint_swap_swap h).commute.eq
    simp only [bandPerm,List.map_cons,List.prod_cons,←mul_assoc,e]
  | trans p q ih jh => exact (ih nd).trans (jh ((used_perm p).nodup_iff.mp nd))

omit [DecidableEq D] [Finite D] in
theorem comp_perm (rot : Perm D) {tr es : List (D×D)} (p : tr.Perm es) :
    comp rot tr = comp rot es := by
  unfold comp
  congr 1
  funext a b
  apply propext
  constructor
  · exact fun xy => xy.imp id p.mem_iff.mp
  · exact fun xy => xy.imp id p.mem_iff.mpr

omit [DecidableEq D] [Finite D] in
theorem proper_of_used {tr : List (D×D)} (nd : (used tr).Nodup) :
    ∀ e∈tr, e.1 ≠ e.2 := by
  intro e he eq
  induction tr with
  | nil => simp at he
  | cons a tr ih =>
    have n := List.nodup_cons.mp nd
    rcases List.mem_cons.mp he with rfl|he
    · exact n.1 (List.mem_cons.mpr (Or.inl eq))
    · exact ih (List.nodup_cons.mp n.2).2 he

omit [Finite D] in
theorem gap_perm (rot : Perm D) {tr es : List (D×D)} (p : tr.Perm es)
    (nd : (used tr).Nodup) : gap rot tr=gap rot es := by
  unfold gap faces
  rw [p.length_eq,band_perm_order p nd,comp_perm rot p]

theorem delete_middle_zero (rot : Perm D) (pre post : List (D×D)) (a b : D)
    (nd : (used (pre++(a,b)::post)).Nodup)
    (h : gap rot (pre++(a,b)::post)=0) : gap rot (pre++post)=0 := by
  have p : (pre++(a,b)::post).Perm ((pre++post)++[(a,b)]) := by
    exact List.perm_middle.trans (by
      simpa only [List.cons_append,List.nil_append] using
        (List.perm_append_comm (l₁:=[(a,b)]) (l₂:=pre++post)))
  exact delete_last_zero rot (pre++post) a b
    (proper_of_used ((used_perm p).nodup_iff.mp nd)) ((gap_perm rot p nd).symm.trans h)

#print axioms band_perm_order
#print axioms delete_middle_zero
end AK3.SSeven.FreeCap.BandDeletion
