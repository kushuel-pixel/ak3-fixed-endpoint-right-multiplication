import AK3RestartUnitTransfer
import AK3RestartActualPortAdapter
import AK3RestartSeedChains
import AK3RestartHistorySeedSpan

namespace AK3.RestartUnitTransfer
open AK3.Class31Orbit (fQuot)
open AK3.RestartCoset AK3.RestartPorts AK3.RestartBands
open AK3.RestartHistory (seedSpan)

noncomputable section
theorem actual_seed_no_unit (J : Subgroup fQuot) (hL : baseL≤J) (hp : J≠⊤)
    (η : Chains J) (hspan : seedSpan J η) : ¬ ∃ e, η=Finsupp.single e 1 := by
  obtain ⟨a,b,c,span⟩ := hspan
  rintro ⟨t,ht⟩
  obtain ⟨hU,hV,hW⟩ := seed_chains J hL
  have Ue : Cbase J U = actualU (bandEdge J) := hU
  have Ve : Cbase J V0 = actualV (bandEdge J) := hV
  have We : Cbase J W = actualW (bandEdge J) := hW
  have he (i j : Fin 8) :
      AK3.RestartSlots.tag (actualRgs J) i.val = AK3.RestartSlots.tag (actualRgs J) j.val ↔
      bandEdge J i=bandEdge J j := actualTag_iff J i j
  apply canonical_no_actual_unit (actualRgs J) (actualRgs_length J) (actualRgs_valid J)
    (checker_actual_base J hL hp) (bandEdge J) he a b c t
  rw [← Ue,← Ve,← We,← span]
  exact ht

end
open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``actual_seed_no_unit
  unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartUnitTransfer
