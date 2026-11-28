import DeleteMany

namespace AK3.SSeven.FreeCap.BandDeletion
open Equiv Switch CapSchedule
variable {D : Type} [DecidableEq D] [Finite D]

/-- A safe attachment trace started on the actual face permutation of
a band graph leaves its deficit unchanged. -/
theorem append_safe (rot : Perm D) {label : D → Letter}
    {p q : Perm D} {trace : List (D×D)} (safe : Safe label p q trace) :
    ∀ base, faces rot base=p → gap rot (base++trace)=gap rot base := by
  classical
  induction safe with
  | done => intro base _; simp
  | @attach p q a b trace ne inFace _ _ ih =>
    intro base hc
    have next : faces rot (base++[(a,b)])=twist p a b := by
      rw [faces_snoc,hc]
    have recurse := ih (base++[(a,b)]) next
    have atHead : gap rot (base++[(a,b)])=gap rot base := by
      rw [gap_snoc rot base a b ne]
      simp [hc,inFace]
    simpa only [List.append_assoc,List.singleton_append] using recurse.trans atHead

/-- Attach a certified safe trace, then erase any collection of bands
from the enlarged graph, as long as no port is used twice. -/
theorem safe_then_erase (rot : Perm D) {label : D → Letter}
    {p q : Perm D} {base trace keep : List (D×D)} (safe : Safe label p q trace)
    (start : faces rot base=p) (baseZero : gap rot base=0)
    (nd : (used (base++trace)).Nodup) (sub : keep.Sublist (base++trace)) :
    gap rot keep=0 :=
  erase_zero rot sub nd ((append_safe rot safe base start).trans baseZero)

#print axioms append_safe
#print axioms safe_then_erase
end AK3.SSeven.FreeCap.BandDeletion
