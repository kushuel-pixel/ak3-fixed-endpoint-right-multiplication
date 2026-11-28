import AK3RestartFineSignature

namespace AK3.RestartFine.Signatures

private theorem mod4_first1 : ∀ c d e f : Fin 4, 5 ≤ mass 1 4 (tuple (1 : Fin 4) c d e f) := by
  decide +kernel
private theorem mod4_first2 : ∀ c d e f : Fin 4, 5 ≤ mass 1 4 (tuple (2 : Fin 4) c d e f) := by
  decide +kernel
private theorem mod4_first3 : ∀ c d e f : Fin 4,
    5 ≤ mass 1 4 (tuple (3 : Fin 4) c d e f) ∨ (c=3 ∧ d=0 ∧ e=0 ∧ f=0) := by
  decide +kernel

theorem mod4_all (b c d e f : Fin 4) :
    5 ≤ mass 1 4 (tuple b c d e f) ∨
    (b=3 ∧ c=3 ∧ d=0 ∧ e=0 ∧ f=0) ∨ (b=0 ∧ c=3 ∧ d=0 ∧ e=0 ∧ f=1) := by
  fin_cases b
  · rcases mod4_first0 c d e f with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inl (mod4_first1 c d e f)
  · exact Or.inl (mod4_first2 c d e f)
  · rcases mod4_first3 c d e f with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl,h⟩)

theorem mod3_minus : ∀ b c d e f : Fin 3, 5 ≤ mass (-1) 3 (tuple b c d e f) := by
  decide +kernel

def lift4 (r : Fin 4) (bit : Fin 2) : Fin 8 :=
  ⟨r.val+4*bit.val,by omega⟩

theorem mod8_case1 : ∀ b c d e f : Fin 2,
    5 ≤ mass 1 8 (tuple (lift4 3 b) (lift4 3 c) (lift4 0 d) (lift4 0 e) (lift4 0 f)) := by
  decide +kernel
theorem mod8_case2 : ∀ b c d e f : Fin 2,
    5 ≤ mass 1 8 (tuple (lift4 0 b) (lift4 3 c) (lift4 0 d) (lift4 0 e) (lift4 1 f)) := by
  decide +kernel

open Lean in
run_cmd do
  for d in [``mod4_all,``mod3_minus,``mod8_case1,``mod8_case2] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine.Signatures
