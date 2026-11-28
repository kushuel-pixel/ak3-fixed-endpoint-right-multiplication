import AddAndErase

namespace AK3.SSeven.FreeCap.ScaffoldBands
open Equiv CapSchedule BandOverlay BandDeletion
variable {D K : Type}

def onPairs (f : D → K) (tr : List (D×D)) : List (K×K) :=
  tr.map fun e => (f e.1,f e.2)

theorem used_onPairs (f : D → K) (tr : List (D×D)) :
    used (onPairs f tr) = (used tr).map f := by
  induction tr with
  | nil => rfl
  | cons e tr ih =>
    change f e.1 :: f e.2 :: used (onPairs f tr) = f e.1 :: f e.2 :: (used tr).map f
    rw [ih]

theorem used_mem {tr : List (D×D)} {a : D} :
    a ∈ used tr ↔ ∃ e∈tr, a=e.1 ∨ a=e.2 := by
  simp [used]

theorem partners [DecidableEq D] (tr : List (D×D)) (nd : (used tr).Nodup)
    (a b : D) (m : (a,b)∈tr) : bandPerm tr a=b ∧ bandPerm tr b=a := by
  induction tr with
  | nil => simp at m
  | cons e tr ih =>
    change (e.1::e.2::used tr).Nodup at nd
    obtain ⟨ha,hb,ht⟩ := by simpa only [List.nodup_cons] using nd
    have h1 : e.1∉used tr := fun h => ha (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp m with eEq|mem
    · subst e
      change swap a b (bandPerm tr a)=b ∧ swap a b (bandPerm tr b)=a
      rw [unused_band tr a h1,unused_band tr b hb,swap_apply_left,swap_apply_right]
      exact ⟨rfl,rfl⟩
    · obtain ⟨eq1,eq2⟩ := ih ht mem
      have aIn : a ∈ used tr := used_mem.mpr ⟨(a,b),mem,.inl rfl⟩
      have bIn : b ∈ used tr := used_mem.mpr ⟨(a,b),mem,.inr rfl⟩
      have ban (x : D) (hx : x∈used tr) : x≠e.1 ∧ x≠e.2 :=
        ⟨fun h => h1 (h ▸ hx),fun h => hb (h ▸ hx)⟩
      change swap e.1 e.2 (bandPerm tr a)=b ∧ swap e.1 e.2 (bandPerm tr b)=a
      rw [eq1,eq2,swap_apply_of_ne_of_ne (ban b bIn).1 (ban b bIn).2,
        swap_apply_of_ne_of_ne (ban a aIn).1 (ban a aIn).2]
      exact ⟨rfl,rfl⟩

theorem pointwise_band [DecidableEq D] {tr : List (D×D)} (nd : (used tr).Nodup)
    (A : Perm D) (h : ∀ e∈tr, A e.1=e.2 ∧ A e.2=e.1)
    (free : ∀ x, x∉ used tr → A x=x) : bandPerm tr=A := by
  apply Equiv.ext
  intro x
  by_cases m : x∈used tr
  · obtain ⟨⟨a,b⟩,mem,e|e⟩ := used_mem.mp m
    · subst x
      exact (partners tr nd a b mem).1.trans (h _ mem).1.symm
    · subst x
      exact (partners tr nd a b mem).2.trans (h _ mem).2.symm
  · exact (unused_band tr x m).trans (free x m).symm

#print axioms used_onPairs
#print axioms pointwise_band
end AK3.SSeven.FreeCap.ScaffoldBands
