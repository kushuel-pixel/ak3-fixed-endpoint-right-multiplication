import DipoleNested

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [DecidableEq D]

def packet (B : List D×List D) := B.2++B.1

omit [DecidableEq D] in
theorem nested_mem (boxes : List (List D×List D)) (d : D) :
    d∈nested boxes ↔ ∃ B∈boxes, d∈packet B := by
  induction boxes with
  | nil => simp [nested]
  | cons B boxes ih =>
    obtain ⟨l,r⟩ := B
    simp only [nested,List.mem_append,ih,List.mem_cons]
    constructor
    · rintro ((le|⟨A,mem,loc⟩)|ri)
      · exact ⟨(l,r),.inl rfl,List.mem_append_right _ le⟩
      · exact ⟨A,.inr mem,loc⟩
      · exact ⟨(l,r),.inl rfl,List.mem_append_left _ ri⟩
    · rintro ⟨A,eq|mem,loc⟩
      · subst A
        rcases List.mem_append.mp loc with ri|le
        · exact .inr ri
        · exact .inl (.inl le)
      · exact .inl (.inr ⟨A,mem,loc⟩)

omit [DecidableEq D] in
theorem box_sep {B : List D×List D} {boxes : List (List D×List D)}
    (nd : (nested (B::boxes)).Nodup) (d : D) :
    d∈packet B → d∉nested boxes := by
  obtain ⟨l,r⟩ := B
  have n : ((r++l)++nested boxes).Nodup := by
    apply (List.perm_append_comm (l₁ := l++nested boxes) (l₂ := r)).nodup_iff.mp at nd
    simpa [nested,List.append_assoc] using nd
  exact fun a b => (List.nodup_append.mp n).2.2 d a d b rfl

omit [DecidableEq D] in
theorem box_nd {boxes : List (List D×List D)} (nd : (nested boxes).Nodup)
    (B : List D×List D) (m : B∈boxes) : (packet B).Nodup := by
  induction boxes with
  | nil => simp at m
  | cons A boxes ih =>
    have n : (packet A ++ nested boxes).Nodup := by
      apply (List.perm_append_comm (l₁ := A.1++nested boxes) (l₂ := A.2)).nodup_iff.mp at nd
      obtain ⟨l,r⟩ := A
      simpa [nested,packet,List.append_assoc] using nd
    rcases List.mem_cons.mp m with rfl|e
    · exact (List.nodup_append.mp n).1
    · exact ih (List.nodup_append.mp n).2.1 e

theorem paired_fixed (boxes : List (List D×List D)) (d : D) (n : d∉nested boxes) :
    pairedRotation boxes d=d := by
  induction boxes with
  | nil => rfl
  | cons B boxes ih =>
    have nq : d∉nested boxes := fun h => n ((nested_mem _ _).mpr (by
      obtain ⟨P,mp,m⟩ := (nested_mem _ _).mp h
      exact ⟨P,List.mem_cons_of_mem _ mp,m⟩))
    have na : d∉packet B := fun h => n ((nested_mem _ _).mpr ⟨B,List.mem_cons_self,h⟩)
    change (packet B).formPerm (pairedRotation boxes d)=d
    rw [ih nq,List.formPerm_apply_of_notMem na]

theorem paired_acts (boxes : List (List D×List D)) (nd : (nested boxes).Nodup)
    (B : List D×List D) (m : B∈boxes) (d : D) (h : d∈packet B) :
    pairedRotation boxes d=(packet B).formPerm d := by
  induction boxes with
  | nil => simp at m
  | cons A boxes ih =>
    change (packet A).formPerm (pairedRotation boxes d)=_
    rcases List.mem_cons.mp m with rfl|mb
    · rw [paired_fixed _ _ (box_sep nd d h)]
    · have nd2 : (nested boxes).Nodup := by
        obtain ⟨l,r⟩ := A
        exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
      rw [ih nd2 mb]
      have m' := List.formPerm_apply_mem_of_mem h
      have b' := (nested_mem boxes _).mpr ⟨B,mb,m'⟩
      exact List.formPerm_apply_of_notMem (fun a' => box_sep nd _ a' b')

theorem packet_step (ext : Perm D) (boxes : List (List D×List D)) (nd : (nested boxes).Nodup)
    (fix : ∀ d∈nested boxes, ext d=d)
    (B : List D×List D) (m : B∈boxes) (d : D) (h : d∈packet B) :
    (ext*pairedRotation boxes) d=(packet B).formPerm d := by
  rw [Perm.mul_apply,paired_acts boxes nd B m d h]
  exact fix _ ((nested_mem _ _).mpr ⟨B,m,List.formPerm_apply_mem_of_mem h⟩)

theorem packet_power (ext : Perm D) (boxes : List (List D×List D)) (nd : (nested boxes).Nodup)
    (fix : ∀ d∈nested boxes, ext d=d)
    (B : List D×List D) (m : B∈boxes) (d : D) (h : d∈packet B) (n : Nat) :
    ((ext*pairedRotation boxes)^n) d=((packet B).formPerm^n) d := by
  have own (i : Nat) : ((packet B).formPerm^i) d∈packet B := by
    induction i with
    | zero => simpa using h
    | succ i ih => rw [pow_succ',Perm.mul_apply]; exact List.formPerm_apply_mem_of_mem ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih]
    exact packet_step ext boxes nd fix B m _ (own n)

#print axioms packet_power
end AK3.SSeven.FreeCap.Dipole
