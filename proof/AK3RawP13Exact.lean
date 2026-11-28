import AK3RawP13Routes

namespace AK3.P13
open AK3.Class31Orbit (fQuot fy)
open AK3.RestartStep13 (prefix13)
open AK3.RestartExit (D3)
open AK3.Class31Route (S E3)
open AK3.WeightedExit (r)
open AK3.RawCN (NOnly COnly)
open Verify.AtomicSemantics (Move wordRun)
noncomputable section

/-- Exact admissible central representatives after stripping independent
powers of the restarted nontrivial row. All signed y-exponents are allowed. -/
inductive Family where
  | allY (j : ℤ)
  | pinchFree (δ : AK3.YBoundary.Relative) (cert : δ.Good)

def Family.core : Family → fQuot
  | .allY j => fy^j
  | .pinchFree δ _ => δ.value

def Family.subgroup : Family → Subgroup fQuot
  | .allY j => AK3.YSeam.K j
  | .pinchFree δ _ => AK3.YBoundary.K δ

theorem Family.separates (f : Family) : Separator f.core f.subgroup := by
  cases f with
  | allY j => exact y_separator j
  | pinchFree δ h => exact pinchfree_separator δ h

/-- Literal E3 and D3 excluded after the exact 13-move restart plus
an arbitrary two-block suffix with the stated re-gauged relative condition. -/
theorem exact_prefix_two (f : Family) (i t : ℤ) (n₀ c₁ n₁ c₂ n₂ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂) (h₂ : NOnly n₂)
    (rel : relative c₁=r^i*f.core*r^t) :
    wordRun (prefix13++((n₀++(c₁++n₁))++(c₂++n₂))) S≠E3 ∧
    wordRun (prefix13++((n₀++(c₁++n₁))++(c₂++n₂))) S≠D3 :=
  literal_prefix_exclusion _
    (projected_two 1 n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel f.separates)
    (projected_two (-3) n₀ c₁ n₁ c₂ n₂ h₀ hc₁ h₁ hc₂ h₂ rel f.separates)

theorem exact_prefix_three (f : Family) (i t : ℤ) (n₀ c₁ n₁ c₂ n₂ c₃ n₃ : List Move)
    (h₀ : NOnly n₀) (hc₁ : COnly c₁) (h₁ : NOnly n₁) (hc₂ : COnly c₂)
    (h₂ : NOnly n₂) (hc₃ : COnly c₃) (h₃ : NOnly n₃)
    (rel : relative c₁=r^i*f.core*r^t) (preserved : Preserved f.subgroup i n₀ c₁ n₁ c₂) :
    wordRun (prefix13++AK3.PhaseThree.rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠E3 ∧
    wordRun (prefix13++AK3.PhaseThree.rawThreeList n₀ c₁ n₁ c₂ n₂ c₃ n₃) S≠D3 :=
  literal_prefix_exclusion _
    (projected_three 1 n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ rel f.separates preserved)
    (projected_three (-3) n₀ c₁ n₁ c₂ n₂ c₃ n₃ h₀ hc₁ h₁ hc₂ h₂ hc₃ h₃ rel f.separates preserved)

/-- Re-gauging really changes the condition unless the relative commutes
with y². Powers of y themselves retain their given integer exponent. -/
theorem relative_y_unchanged (c : List Move) (j : ℤ)
    (h : AK3.YSeam.relativeFirst c=fy^j) : relative c=fy^j := by
  unfold relative seedGauge
  rw [h]
  have e := (Commute.zpow_zpow_self fy (2:ℤ) j).symm.eq
  calc
    _ = (fy ^ (2:ℤ))⁻¹*(fy^j*fy^(2:ℤ)) := by group
    _ = _ := by rw [e]; group

end
open Lean in
run_cmd do
  for d in [``Family.separates,``exact_prefix_two,``exact_prefix_three,``relative_y_unchanged] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.P13
