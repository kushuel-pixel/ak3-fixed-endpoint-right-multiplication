import SeamPull

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandDeletion BandOverlay ScaffoldBands SewnCount CapSchedule
variable {D : Type} [DecidableEq D]

private theorem comp_match_to (rot : Perm D) {l r : List (D×D)}
    (nd : (used l).Nodup) (p : bandPerm l=bandPerm r)
    {a b : D} (h : (comp rot l).r a b) : (comp rot r).r a b := by
  apply Quotient.exact
  apply closure_respects _ h
  intro x y e
  rcases e with e|e
  · subst y
    exact cls_rot rot r x
  · have m := (partners l nd x y e).1
    rw [p] at m
    rw [←m]
    exact (cls_product rot r r (fun _ t => t) x).symm

theorem matching_gap_eq (rot : Perm D) {l r : List (D×D)}
    (nl : (used l).Nodup) (nr : (used r).Nodup) (u : (used l).Perm (used r))
    (p : bandPerm l=bandPerm r) : gap rot l=gap rot r := by
  have c : comp rot l=comp rot r := by
    ext a b
    exact ⟨comp_match_to rot nl p,comp_match_to rot nr p.symm⟩
  have le (k : List (D×D)) : (used k).length=2*k.length := by
    induction k with
    | nil => rfl
    | cons e k ih =>
      change (e.1::e.2::used k).length=_
      simp only [List.length_cons,ih]
      omega
  have len := u.length_eq
  rw [le,le] at len
  have eq : l.length=r.length := by omega
  unfold gap Switch.deficit faces
  rw [p,c,eq]

omit [DecidableEq D] in
theorem used_pair_end (tr : List (D×D)) (a b : D) :
    (used (tr++[(a,b)])).Perm (a::b::used tr) := by
  rw [used_append]
  simpa only [used,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,
    List.nil_append] using (List.perm_append_comm (l₁ := used tr) (l₂ := [a,b]))

theorem band_snoc (tr : List (D×D)) (a b : D) :
    bandPerm (tr++[(a,b)])=bandPerm tr * swap a b := by simp [bandPerm]

theorem pull_append_gap {rot : Perm D} {tr rest : List (D×D)} {a b : D}
    (h : Pull rot tr a b rest) (x y : D)
    (nd : (used (tr++[(x,y)])).Nodup) :
    gap rot (tr++[(x,y)])=gap rot ((rest++[(a,b)])++[(x,y)]) := by
  have u := ((used_pair_end tr x y).trans
    (((h.used_exact.trans (used_pair_end rest a b).symm).cons y).cons x)).trans
      (used_pair_end (rest++[(a,b)]) x y).symm
  apply matching_gap_eq rot nd (u.nodup_iff.mp nd) u
  rw [band_snoc,band_snoc,h.product_exact]

#print axioms matching_gap_eq
#print axioms pull_append_gap
end AK3.SSeven.FreeCap.Seam
