import AK3TerminalObservedGauges

namespace AK3.SeedTransfer
open AK3.Terminal.Frontier (ObservedCut observedPair observedPrefix observed_word)
open AK3.Class31Route (S E3)
open AK3.RestartExit (D3 project xY)
open AK3.WeightedExit (r)
open AK3.RawCN (NOnly COnly)
open AK3.P13 (Family)
open AK3.PhaseThree (rawThreeList)
open Verify.AtomicSemantics (WordState Move wordRun evalState)
noncomputable section

private theorem wordAppend (a b : List Move) (p : WordState) :
    wordRun (a++b) p=wordRun b (wordRun a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons m a ih => exact ih _

theorem observed_projected_two (o : ObservedCut) (f : Family) (i t k : ℤ)
    (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relative (observedGauge o) c₁=r^i*f.core*r^t) :
    project (evalState (wordRun (observedPrefix o++twoList n₀ c₁ n₁ c₂ n₂) S))≠(1,xY k) := by
  rw [wordAppend,observed_word]
  exact projected_two _ _ (observed_seed o) f i t k n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel

theorem observed_projected_three (o : ObservedCut) (f : Family) (i t k : ℤ)
    (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hc₃ : COnly c₃) (h₃ : NOnly n₃)
    (rel : relative (observedGauge o) c₁=r^i*f.core*r^t)
    (keep : Preserved (observedPair o) (observedGauge o) f.subgroup i n₀ c₁ n₁ c₂) :
    project (evalState (wordRun (observedPrefix o++rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S))≠(1,xY k) := by
  rw [wordAppend,observed_word]
  exact projected_three _ _ (observed_seed o) f i t k n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ rel keep

theorem observed_literal_two (o : ObservedCut) (f : Family) (i t : ℤ)
    (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relative (observedGauge o) c₁=r^i*f.core*r^t) :
    wordRun (observedPrefix o++twoList n₀ c₁ n₁ c₂ n₂) S≠E3 ∧
    wordRun (observedPrefix o++twoList n₀ c₁ n₁ c₂ n₂) S≠D3 :=
  literal_adapter _
    (observed_projected_two o f i t 1 n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel)
    (observed_projected_two o f i t (-3) n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel)

theorem observed_literal_three (o : ObservedCut) (f : Family) (i t : ℤ)
    (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (hc₃ : COnly c₃) (h₃ : NOnly n₃)
    (rel : relative (observedGauge o) c₁=r^i*f.core*r^t)
    (keep : Preserved (observedPair o) (observedGauge o) f.subgroup i n₀ c₁ n₁ c₂) :
    wordRun (observedPrefix o++rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠E3 ∧
    wordRun (observedPrefix o++rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠D3 :=
  literal_adapter _
    (observed_projected_three o f i t 1 n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ rel keep)
    (observed_projected_three o f i t (-3) n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ rel keep)

end
open Lean in
run_cmd do
  for d in [``observed_projected_two,``observed_projected_three,``observed_literal_two,``observed_literal_three] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.SeedTransfer
