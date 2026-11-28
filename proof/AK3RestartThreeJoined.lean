import AK3RestartThreeChronology
import AK3RestartThreeMergerThin
import AK3RestartRefinedControls

namespace AK3.RestartThree
open AK3.Class31Orbit (fQuot)
open AK3.RestartHistory AK3.RestartP0 AK3.RestartBands
open AK3.RestartScalarControls
noncomputable section

/-- Necessary for every history satisfying the fixed proper-J premises. -/
theorem pzero_three_classification (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (s : Frame) (h : History J initial s) (g : Verify.F) (k p q n : ℤ) (hn : n ≠ 0)
    (mem : g*(target k p q)^n*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    TwoCases k p q :=
  actual_classification_if_noMerge J hL hp (AK3.RestartMergerThin.no_ABE_merger J hL hp)
    s h g k p q n hn mem

private theorem first_is_target : target 0 (-1) 2 = FreeGroup.mk firstWord := by
  unfold target
  rw [zpow_zero,mul_one]
  rfl

private theorem second_is_target : target 0 3 (-1) = FreeGroup.mk secondWord := by
  unfold target
  rw [zpow_zero,mul_one]
  rfl

/-- Both cases have actual witnesses at zero history (not in every history). -/
theorem pzero_three_zero_history (k p q n : ℤ) (h : TwoCases k p q) :
    ∃ g : Verify.F, g*(target k p q)^n*g⁻¹ ∈ Subgroup.closure {(actual initial).1,(actual initial).2} := by
  let K : Subgroup Verify.F := Subgroup.closure {(actual initial).1,(actual initial).2}
  have pow (z : Verify.F) (g : Verify.F) (hg : g*z*g⁻¹ ∈ K) :
      g*z^n*g⁻¹ ∈ K := by
    have eq := map_zpow (MulAut.conj g).toMonoidHom z n
    change g*z^n*g⁻¹ = (g*z*g⁻¹)^n at eq
    rw [eq]
    exact K.zpow_mem hg n
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [first_is_target]
    obtain ⟨g,hg⟩ := zero_history_positive.1
    exact ⟨g,pow _ _ hg⟩
  · rw [second_is_target]
    obtain ⟨g,hg⟩ := zero_history_positive.2
    exact ⟨g,pow _ _ hg⟩

theorem pzero_three_iff_at_zero (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (k p q n : ℤ) (hn : n ≠ 0) :
    (∃ g : Verify.F, g*(target k p q)^n*g⁻¹ ∈ Subgroup.closure {(actual initial).1,(actual initial).2}) ↔
      TwoCases k p q := by
  constructor
  · rintro ⟨g,hg⟩
    exact pzero_three_classification J hL hp initial History.nil g k p q n hn hg
  · exact pzero_three_zero_history k p q n

end
open Lean in
run_cmd do
  for d in [``pzero_three_classification,``pzero_three_zero_history,``pzero_three_iff_at_zero] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartThree
