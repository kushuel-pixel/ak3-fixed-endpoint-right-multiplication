import ExactOverlay

namespace AK3.SSeven.FreeCap.BandOverlay
open Equiv Switch CapSchedule Surgery
variable {B : Type} [DecidableEq B]

theorem unused_band (tr : List (B×B)) (x : B) (h : x ∉ used tr) :
    bandPerm tr x=x := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    have ha : x≠e.1 := by intro g; exact h (by simp [used,g])
    have hb : x≠e.2 := by intro g; exact h (by simp [used,g])
    have ht : x∉used tr := by
      intro m
      apply h
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    change swap e.1 e.2 (bandPerm tr x)=x
    rw [ih ht,swap_apply_of_ne_of_ne ha hb]

theorem band_invol (tr : List (B×B)) (h : (used tr).Nodup) :
    ∀ x, bandPerm tr (bandPerm tr x)=x := by
  induction tr with
  | nil => intro x; rfl
  | cons e tr ih =>
    change (e.1::e.2::used tr).Nodup at h
    obtain ⟨ha,h⟩ := List.nodup_cons.mp h
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp h
    intro x
    let s := swap e.1 e.2
    let t := bandPerm tr
    have a : t e.1=e.1 := unused_band tr _ (fun h => ha (List.mem_cons_of_mem _ h))
    have b : t e.2=e.2 := unused_band tr _ hb
    have eq (y : B) : t (s y) = s (t y) := by
      have e1 : t y=e.1 ↔ y=e.1 := by rw [←a,Equiv.apply_eq_iff_eq]; rw [a]
      have e2 : t y=e.2 ↔ y=e.2 := by rw [←b,Equiv.apply_eq_iff_eq]; rw [b]
      simp only [s,swap_apply_def,e1,e2]
      split_ifs <;> simp [a,b]
    change s (t (s (t x)))=x
    rw [eq,ih ht]
    exact swap_apply_self _ _ _

theorem actual_edges_invol {ds : List Cell}
    {tr : List (Boundary ds×Boundary ds)}
    (h : (used tr).Perm (perimeter ds)) :
    ∀ x, edgeAfter ds tr (edgeAfter ds tr x)=x := by
  have nd := h.nodup_iff.mpr (List.nodup_finRange _)
  have hA : originalMate ds * originalMate ds=1 := by
    ext x; exact originalMate_twice ds x
  have hB : bandPerm tr*bandPerm tr=1 := by
    apply Equiv.ext; intro x; exact band_invol tr nd x
  intro x
  have e : edgeAfter ds tr*edgeAfter ds tr=1 := by
    rw [edgeAfter,aug_prod,hA,hB]
    ext x
    rcases addPorts.surjective x with ⟨y,rfl⟩
    rcases y with y|b
    · simp only [aug_lift,Perm.one_apply]
    · change aug (1 : Perm (Original ds)) 1 (port b) = port b
      simp
  exact Equiv.congr_fun e x

#print axioms band_invol
#print axioms actual_edges_invol
end AK3.SSeven.FreeCap.BandOverlay
