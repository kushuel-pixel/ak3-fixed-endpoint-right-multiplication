import DipoleComponent

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type} [Finite D] [DecidableEq D]

theorem switched_faces (p : Perm D) (es : List (D×D)) (a b : D)
    (nd : (used es).Nodup) :
    faces (twist p a b) es =
      twist (faces p es) (bandPerm es a) (bandPerm es b) := by
  have inv := matching_square nd
  have inv' (x : D) : bandPerm es (bandPerm es x)=x :=
    congrArg (fun q : Perm D => q x) inv
  ext x
  change p (swap a b (bandPerm es x)) =
    p (bandPerm es (swap (bandPerm es a) (bandPerm es b) x))
  by_cases ha : x=bandPerm es a
  · subst x; rw [inv',swap_apply_left,swap_apply_left,inv']
  · by_cases hb : x=bandPerm es b
    · subst x; rw [inv',swap_apply_right,swap_apply_right,inv']
    · have ha' : bandPerm es x≠a := fun e => ha ((inv' x).symm.trans (congrArg (bandPerm es) e))
      have hb' : bandPerm es x≠b := fun e => hb ((inv' x).symm.trans (congrArg (bandPerm es) e))
      rw [swap_apply_of_ne_of_ne ha hb,swap_apply_of_ne_of_ne ha' hb']

/-- Splitting a vertex along a contiguous pair of sectors cannot
introduce genus in a planar ribbon graph. No restriction is needed
on edges between the two new vertex intervals. -/
theorem split_zero (p : Perm D) (es : List (D×D)) (a b : D) (ab : a≠b)
    (joined : p.SameCycle a b) (nd : (used es).Nodup) (z : gap p es=0) :
    gap (twist p a b) es=0 := by
  classical
  let q := twist p a b
  let A := bandPerm es
  have vv := card_split ab joined
  have cc := comp_split_or_same p es a b joined
  have f := switched_faces p es a b nd
  have ne : A a≠A b := fun h => ab (A.injective h)
  have nn := gap_nonnegative q es (proper_of_used nd)
  have cs (x : D) : cls q es (A x)=cls q es x :=
    cls_product q es es (fun _ h => h) x
  have comp_eq (co : (comp q es).r (A a) (A b)) : (comp q es).r a b :=
    Quotient.exact ((cs a).symm.trans ((Quotient.sound co).trans (cs b)))
  change gap q es=0
  unfold gap deficit at z nn ⊢
  change Nat.card (Orbits q)=Nat.card (Orbits p)+1 at vv
  change Nat.card (Quotient (comp q es))=
    Nat.card (Quotient (comp p es)) + (if (comp q es).r a b then 0 else 1) at cc
  change faces q es=twist (faces p es) (A a) (A b) at f
  by_cases co : (comp q es).r a b
  · simp only [ite_eq_left co,add_zero] at cc
    by_cases inside : (faces p es).SameCycle (A a) (A b)
    · have ff := card_split ne inside
      rw [f,ff,vv,cc] at nn
      omega
    · have ff := card_merge ne inside
      rw [f,vv,cc]
      omega
  · simp only [ite_eq_right co] at cc
    have outside : ¬ (faces q es).SameCycle (A a) (A b) :=
      fun h => co (comp_eq (face_within q es h))
    have joined' : (faces p es).SameCycle (A a) (A b) := by
      by_contra h
      exact outside (f ▸ (switch_toggle ne).mpr h)
    have ff := card_split ne joined'
    rw [f,ff,vv,cc]
    omega

#print axioms switched_faces
#print axioms split_zero
end AK3.SSeven.FreeCap.Dipole
