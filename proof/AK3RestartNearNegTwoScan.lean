import AK3RestartNearHeightAffine

namespace AK3.RestartNearHeight
open AK3.RestartFine.Signatures (tuple)

def residualRow₁ : Fin 6 → ℤ := tuple (1 : Fin 4) 0 2 0 0
def residualRow₂ : Fin 6 → ℤ := tuple (0 : Fin 4) 3 3 0 1

private theorem row0 : ∀ c d e f : Fin 4, 5 ≤ mass 1 (-2) (-2) 4 (tuple (0 : Fin 4) c d e f) ∨ (c=3 ∧ d=3 ∧ e=0 ∧ f=1) := by
  decide +kernel
private theorem row1 : ∀ c d e f : Fin 4, 5 ≤ mass 1 (-2) (-2) 4 (tuple (1 : Fin 4) c d e f) ∨ (c=0 ∧ d=2 ∧ e=0 ∧ f=0) := by
  decide +kernel
private theorem row2 : ∀ c d e f : Fin 4, 5 ≤ mass 1 (-2) (-2) 4 (tuple (2 : Fin 4) c d e f) := by
  decide +kernel
private theorem row3 : ∀ c d e f : Fin 4, 5 ≤ mass 1 (-2) (-2) 4 (tuple (3 : Fin 4) c d e f) := by
  decide +kernel
theorem residual_scan (b c d e f : Fin 4) :
    5 ≤ mass 1 (-2) (-2) 4 (tuple b c d e f) ∨ tuple b c d e f = residualRow₁ ∨ tuple b c d e f = residualRow₂ := by
  fin_cases b
  · rcases row0 c d e f with h | h
    · exact Or.inl h
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact Or.inr (Or.inr rfl)
  · rcases row1 c d e f with h | h
    · exact Or.inl h
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact Or.inr (Or.inl rfl)
  · exact Or.inl (row2 c d e f)
  · exact Or.inl (row3 c d e f)

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``residual_scan
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
