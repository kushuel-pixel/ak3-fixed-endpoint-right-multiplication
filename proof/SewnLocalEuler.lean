import AnchoredSeal
import AddAndErase

namespace AK3.SSeven.FreeCap.Anchored
open Equiv SewnCount Switch BandDeletion BandOverlay
variable {D : Type} [Finite D] [DecidableEq D]

private theorem same_after_attach_reflects (rot : Perm D) (tr : List (D×D))
    (a x y : D) (xy : (comp rot tr).r x y)
    (safe : (comp rot tr).r a x → (faces rot tr).SameCycle a x)
    (walk : (faces rot (tr++[(a,x)])).SameCycle x y) :
    (faces rot tr).SameCycle x y := by
  classical
  let p := faces rot tr
  let f : D → Orbits p := fun u => if (comp rot tr).r x u then orbitRep p u else orbitRep p x
  have step (u : D) : f u = f (p u) := by
    have e : (comp rot tr).r u (p u) :=
      face_within rot tr (show p.SameCycle u (p u) from ⟨1,by simp⟩)
    have same : (comp rot tr).r x (p u) ↔ (comp rot tr).r x u :=
      ⟨fun h => (comp rot tr).trans h ((comp rot tr).symm e),fun h => (comp rot tr).trans h e⟩
    simp only [f,same]
    split
    · exact orbit_step p u
    · rfl
  have ax : f a=f x := by
    by_cases e : (comp rot tr).r x a
    · have s : orbitRep p a = orbitRep p x := Quotient.sound (safe ((comp rot tr).symm e))
      simp [f,e,s]
    · simp [f,e]
  rw [faces_snoc] at walk
  have same := same_from_step (p := twist p a x) (f := f) (fun u => by
    change f u = f (p (swap a x u))
    exact (swap_respects_value ax u).symm.trans (step _)) walk
  have e : orbitRep p x=orbitRep p y := by simpa [f,(comp rot tr).refl,xy] using same
  exact Quotient.exact e

private theorem zero_attach_same (rot : Perm D) (tr : List (D×D))
    (a x : D) (ne : a≠x) (before : gap rot tr=0)
    (after : gap rot (tr++[(a,x)])=0) (co : (comp rot tr).r a x) :
    (faces rot tr).SameCycle a x := by
  classical
  by_contra h
  rw [gap_snoc rot tr a x ne,before] at after
  simp [co,h] at after

/-- Local smoothing of two adjacent outside letters in a planar sewn
diagram. Remove their two bands, and join the other ends. This creates
no Euler defect. All slots, including the two now unpaired, stay in the
rotation; pruning them is a separate operation. -/
theorem smoothing_zero_of_walk (rot : Perm D) (tr : List (D×D))
    (a b x y : D) (ax : a≠x) (by' : b≠y) (xy : x≠y)
    (xb : (faces rot (tr++[(a,x)])).SameCycle x b)
    (z0 : gap rot tr=0) (z1 : gap rot (tr++[(a,x)])=0)
    (z2 : gap rot ((tr++[(a,x)])++[(b,y)])=0) :
    gap rot (tr++[(x,y)])=0 := by
  classical
  rw [gap_snoc rot tr x y xy,z0]
  by_cases compXY : (comp rot tr).r x y
  · have extend (m n : D) (e : (comp rot tr).r m n) :
        (comp rot (tr++[(a,x)])).r m n := by
      induction e with
      | rel u v e =>
        apply comp_link
        rcases e with e|e
        · exact .inl e
        · exact .inr (List.mem_append_left _ e)
      | refl => exact (comp rot _).refl _
      | symm _ _ _ ih => exact (comp rot _).symm ih
      | trans _ _ _ _ _ ih jh => exact (comp rot _).trans ih jh
    have retain := extend x y compXY
    have cxb := face_within rot (tr++[(a,x)]) xb
    have cby := (comp rot (tr++[(a,x)])).trans
      ((comp rot (tr++[(a,x)])).symm cxb) retain
    have fby := zero_attach_same rot (tr++[(a,x)]) b y by' z1 z2 cby
    have fxy := same_after_attach_reflects rot tr a x y compXY
      (zero_attach_same rot tr a x ax z0 z1) (xb.trans fby)
    simp [fxy]
  · simp [compXY]

/-- Deleted outside slots can stay in the rotation as fixed mate slots.
The local smoothing remains valid across any such inactive interval. -/
theorem inactive_interval_smoothing_zero (rot : Perm D) (tr : List (D×D))
    (a b x y : D) (n : Nat) (hn : 0<n) (ab : (rot^n) a=b)
    (ax : a≠x) (by' : b≠y) (xy : x≠y) (fixed : bandPerm tr a=a)
    (inactive : ∀ j, 0<j → j<n →
      bandPerm (tr++[(a,x)]) ((rot^j) a)=(rot^j) a)
    (z0 : gap rot tr=0) (z1 : gap rot (tr++[(a,x)])=0)
    (z2 : gap rot ((tr++[(a,x)])++[(b,y)])=0) :
    gap rot (tr++[(x,y)])=0 := by
  classical
  let p := faces rot (tr++[(a,x)])
  have px : p x = rot a := by
    change (faces rot (tr++[(a,x)])) x = _
    rw [faces_snoc]
    change rot (bandPerm tr (swap a x x)) = rot a
    rw [Equiv.swap_apply_right,fixed]
  have track (j : Nat) (pos : 0<j) (bound : j≤n) : (p^j) x=(rot^j) a := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj : j=0
      · subst j; simpa using px
      · rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih (by omega) (by omega)]
        change rot (bandPerm (tr++[(a,x)]) ((rot^j) a))=_
        rw [inactive j (by omega) (by omega)]
  have xb : p.SameCycle x b := ⟨n,by rw [zpow_natCast,track n hn le_rfl,ab]⟩
  exact smoothing_zero_of_walk rot tr a b x y ax by' xy xb z0 z1 z2

#print axioms smoothing_zero_of_walk
#print axioms inactive_interval_smoothing_zero
end AK3.SSeven.FreeCap.Anchored
