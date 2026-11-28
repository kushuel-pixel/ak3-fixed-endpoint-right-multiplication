import AK3RestartFamilyNearSpelling
import AK3RestartFamilyFarSpelling
import AK3RestartRefinedBound

namespace AK3.RestartFamily
open AK3.Class31Orbit (fQuot)
open AK3.RestartHistory AK3.RestartBands
open AK3.RestartRefined (xCount bound pzero_history_xCount_lower)
open Verify.AtomicSemantics

theorem all_history_excludes_short_spelling (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n : ℤ) (s : Frame) (hh : History J (frame n) s)
    (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v) = (1,0)) (small : xCount v ≤ 4)
    (e : ℤ) (he : e ≠ 0) :
    g * (FreeGroup.mk v)^e * g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  by_cases h₀ : n = 0
  · subst n
    rw [frame_zero] at hh
    intro bad
    have e₀ := pzero_history_xCount_lower J hL hp s hh g v 1 0 e hv he bad
    have eb : bound 1 0 = 5 := by decide
    omega
  by_cases hm : n = -1
  · exact AK3.RestartFine.Spelling.near_history_excludes_short_spelling J hL hp n (Or.inl hm) s hh g v hv small e he
  by_cases hp₁ : n = 1
  · exact AK3.RestartFine.Spelling.near_history_excludes_short_spelling J hL hp n (Or.inr hp₁) s hh g v hv small e he
  have hb : 2 ≤ n.natAbs := by omega
  exact AK3.RestartSpelling.far_history_excludes_short_spelling J hL hp n hb s hh g v hv small e he

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``all_history_excludes_short_spelling
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartFamily
