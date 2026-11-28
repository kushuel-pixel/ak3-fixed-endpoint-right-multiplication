import DeleteAnywhere

namespace AK3.SSeven.FreeCap.BandDeletion
open Equiv CapSchedule
variable {D : Type} [DecidableEq D] [Finite D]

theorem erase_sublist (rot : Perm D) {keep full : List (D×D)}
    (s : keep.Sublist full) :
    ∀ pre, (used (pre++full)).Nodup → gap rot (pre++full)=0 → gap rot (pre++keep)=0 := by
  induction s with
  | slnil => intro pre nd h; exact h
  | @cons _ suf e _ ih =>
    intro pre nd h
    obtain ⟨a,b⟩ := e
    have hn := delete_middle_zero rot pre _ a b nd h
    have u := (List.Sublist.cons (a,b) (List.Sublist.refl suf)).append_left pre
    have eu := u.flatMap (fun p : D×D => [p.1,p.2])
    exact ih pre (eu.nodup nd) hn
  | cons_cons e s ih =>
    intro pre nd h
    have e1 := ih (pre++[e])
    simp only [List.append_assoc,List.singleton_append] at e1
    exact e1 nd h

/-- Arbitrarily many bands may be erased from a zero-deficit ribbon
graph, with original vertex slots kept. There is no bound on the number
of bands or ports. -/
theorem erase_zero (rot : Perm D) {keep full : List (D×D)}
    (s : keep.Sublist full) (nd : (used full).Nodup) (h : gap rot full=0) :
    gap rot keep=0 :=
  erase_sublist rot s [] nd h

#print axioms erase_zero
end AK3.SSeven.FreeCap.BandDeletion
