import SingleBoundary
import SeamMatching

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands

section
variable {D : Type} [DecidableEq D]

omit [DecidableEq D] in
theorem comp_append_same (p : Perm D) (es : List (D×D)) (a b : D)
    (inside : (comp p es).r a b) :
    comp p (es++[(a,b)])=comp p es := by
  ext x y
  constructor
  · intro h
    apply Quotient.exact
    apply closure_respects _ h
    intro i j ev
    rcases ev with rfl|ev
    · exact cls_rot _ _ _
    · rcases List.mem_append.mp ev with ht|ht
      · exact cls_band _ _ ht
      · have eq := List.mem_singleton.mp ht
        cases eq
        exact Quotient.sound inside
  · intro h
    apply Quotient.exact
    apply closure_respects _ h
    intro i j ev
    rcases ev with rfl|ev
    · exact cls_rot _ _ _
    · exact cls_band _ _ (List.mem_append_left _ ev)

theorem comp_switch_forward (p : Perm D) (es : List (D×D)) (a b : D)
    (known : (comp p es).r a b) {x y : D} :
    (comp (twist p a b) es).r x y → (comp p es).r x y := by
  intro h
  apply Quotient.exact
  apply closure_respects _ h
  intro i j ev
  rcases ev with rfl|ev
  · change cls p es i=cls p es (p (swap a b i))
    exact (swap_respects_value (Quotient.sound known) i).symm.trans (cls_rot _ _ _)
  · exact cls_band _ _ ev

theorem comp_join_after_switch (p : Perm D) (es : List (D×D)) (a b : D) :
    comp (twist p a b) (es++[(a,b)])=comp p (es++[(a,b)]) := by
  let es' := es++[(a,b)]
  have link (r : Perm D) : (comp r es').r a b :=
    Quotient.exact (cls_band r es' (by simp [es']))
  ext x y
  constructor
  · exact comp_switch_forward p es' a b (link p)
  · intro h
    apply comp_switch_forward (twist p a b) es' a b (link _) 
    rwa [twist_twice]

open scoped Classical in
theorem comp_split_or_same [Finite D] (p : Perm D) (es : List (D×D)) (a b : D)
    (same : p.SameCycle a b) :
    Nat.card (Quotient (comp (twist p a b) es)) =
      Nat.card (Quotient (comp p es)) +
        if (comp (twist p a b) es).r a b then 0 else 1 := by
  classical
  have eq : Nat.card (joinedComponents (comp (twist p a b) es) a b) =
      Nat.card (Quotient (comp p es)) := by
    rw [←Nat.card_congr (comp_snoc (twist p a b) es a b),comp_join_after_switch,
      comp_append_same p es a b (Quotient.exact (same_from_step (cls_rot p es) same))]
  by_cases inside : (comp (twist p a b) es).r a b
  · rw [component_same _ _ _ inside] at eq
    simpa [inside] using eq
  · have n := component_merge (comp (twist p a b) es) a b inside
    simp only [ite_eq_right inside]
    omega

end
#print axioms comp_join_after_switch
#print axioms comp_split_or_same
end AK3.SSeven.FreeCap.Dipole
