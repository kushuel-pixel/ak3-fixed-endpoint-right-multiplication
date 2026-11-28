import AK3RestartHeightFar
import AK3RestartFarExceptionFinal

namespace AK3.RestartHeightOne
open AK3.Class31Orbit (fQuot)
open AK3.RestartHistory AK3.RestartFamily AK3.RestartBands Verify.AtomicSemantics
open AK3.RestartRefined (xCount)

theorem all_far_heights_excluded (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (n height : ℤ) (hn : 2 ≤ n.natAbs) (s : Frame) (hh : History J (frame n) s)
    (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v) = (1,height)) (small : xCount v ≤ 3)
    (e : ℤ) (he : e ≠ 0) :
    g * (FreeGroup.mk v)^e * g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  intro bad
  obtain ⟨nn,sh⟩ := actual_far_filter J hL hp n height hn s hh g v hv small e he bad
  subst n
  subst height
  exact AK3.RestartFarException.exception_history_excludes_short_spelling J hL hp s hh g v hv small e he bad

open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``all_far_heights_excluded
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartHeightOne
