import DipoleSeal

namespace AK3.SSeven.FreeCap.Dipole
open Equiv Switch SewnCount BandDeletion BandOverlay Seam CapSchedule ScaffoldBands
variable {D : Type}

def corePackets (a : D) : List (D×D) → List (List D×List D)
  | [] => []
  | [(q,p)] => [([p,a],[q])]
  | (q,p)::e::es => ([p],[q]) :: corePackets a (e::es)

def mirrorPackets (a b : D) : List (D×D) → List (List D×List D)
  | [] => []
  | [(q,p)] => [([p,a],[q,b])]
  | (q,p)::e::es => ([p],[q,b]) :: corePackets a (e::es)

theorem core_shape (a : D) (todo : List (D×D)) (ne : todo≠[]) :
    nested (corePackets a todo) = todo.map Prod.snd++[a]++(todo.map Prod.fst).reverse := by
  induction todo with
  | nil => exact False.elim (ne rfl)
  | cons e todo ih =>
    obtain ⟨q,p⟩ := e
    cases todo with
    | nil => rfl
    | cons e es =>
      simp only [corePackets,nested,List.map_cons,List.reverse_cons]
      rw [ih (by simp)]
      simp [List.append_assoc]

theorem mirror_shape (a b : D) (todo : List (D×D)) (ne : todo≠[]) :
    nested (mirrorPackets a b todo) = todo.map Prod.snd++[a]++(todo.map Prod.fst).reverse++[b] := by
  cases todo with
  | nil => exact False.elim (ne rfl)
  | cons e todo =>
    obtain ⟨q,p⟩ := e
    cases todo with
    | nil => rfl
    | cons e es =>
      simp only [mirrorPackets,nested,List.map_cons,List.reverse_cons]
      rw [core_shape a _ (by simp)]
      simp [List.append_assoc]

theorem core_nonempty (a : D) (todo : List (D×D)) :
    ∀ B∈corePackets a todo, B.1≠[] ∧ B.2≠[] := by
  induction todo with
  | nil => simp [corePackets]
  | cons e todo ih =>
    obtain ⟨q,p⟩ := e
    cases todo with
    | nil => simp [corePackets]
    | cons e es =>
      intro B h
      rcases List.mem_cons.mp h with rfl|m
      · simp
      · exact ih B m

theorem mirror_nonempty (a b : D) (todo : List (D×D)) :
    ∀ B∈mirrorPackets a b todo, B.1≠[] ∧ B.2≠[] := by
  cases todo with
  | nil => simp [mirrorPackets]
  | cons e todo =>
    obtain ⟨q,p⟩ := e
    cases todo with
    | nil => simp [mirrorPackets]
    | cons e es =>
      intro B h
      rcases List.mem_cons.mp h with rfl|m
      · simp
      · exact core_nonempty a _ B m

theorem core_entry (a : D) (todo : List (D×D)) (e : D×D) (m : e∈todo) :
    ∃ B∈corePackets a todo, [e.1,e.2].Sublist (packet B) ∧
      ∀ d∈packet B, d=e.1 ∨ d=e.2 ∨ d=a := by
  induction todo with
  | nil => simp at m
  | cons h todo ih =>
    obtain ⟨q,p⟩ := h
    cases todo with
    | nil =>
      obtain rfl := List.mem_singleton.mp m
      exact ⟨([p,a],[q]),by simp [corePackets],
        List.sublist_append_left _ _,by simp [packet]⟩
    | cons t ts =>
      rcases List.mem_cons.mp m with rfl|mem
      · exact ⟨([p],[q]),by simp [corePackets],.refl _,by simp [packet]⟩
      · obtain ⟨B,mB,h,s⟩ := ih mem
        exact ⟨B,List.mem_cons_of_mem _ mB,h,s⟩

theorem mirror_entry (a b : D) (todo : List (D×D)) (e : D×D) (m : e∈todo) :
    ∃ B∈mirrorPackets a b todo, [e.1,e.2].Sublist (packet B) ∧
      ∀ d∈packet B, d=e.1 ∨ d=e.2 ∨ d=a ∨ d=b := by
  cases todo with
  | nil => simp at m
  | cons h todo =>
    obtain ⟨q,p⟩ := h
    cases todo with
    | nil =>
      obtain rfl := List.mem_singleton.mp m
      refine ⟨([p,a],[q,b]),by simp [mirrorPackets],?_,?_⟩
      · exact ((((List.Sublist.refl []).cons a).cons_cons p).cons b).cons_cons q
      · intro d h
        simp only [packet,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
        tauto
    | cons t ts =>
      rcases List.mem_cons.mp m with rfl|mem
      · refine ⟨([p],[q,b]),by simp [mirrorPackets],?_,?_⟩
        · exact ((List.Sublist.refl [p]).cons b).cons_cons q
        · intro d h
          simp only [packet,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
          tauto
      · obtain ⟨B,mB,h,s⟩ := core_entry a (t::ts) e mem
        exact ⟨B,List.mem_cons_of_mem _ mB,h,fun d k => (s d k).imp_right (Or.imp_right Or.inl)⟩

#print axioms mirror_shape
#print axioms mirror_entry
end AK3.SSeven.FreeCap.Dipole
