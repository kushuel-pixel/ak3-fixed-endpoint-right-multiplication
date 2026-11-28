import AK3RestartThreeFiveFoldThin
import AK3RestartActualPortAdapter
import AK3RestartActualPortsCapacity

namespace AK3.RestartMergerThin
open AK3.Class31Orbit (fQuot fx)
open AK3.RestartCoset AK3.RestartPorts AK3.RestartSlots
open AK3.RestartBands (baseL)
noncomputable section
variable (J : Subgroup fQuot)

def balance (i : Fin 8) : ℤ :=
  4*(srcPhase i+vertexOffset J (srcIdx i)) - 3*(dstPhase i+vertexOffset J (dstIdx i))

theorem exact_same_band_balance (hL : baseL ≤ J) (hp : J ≠ ⊤) (i j : Fin 8)
    (e : bandEdge J i = bandEdge J j) :
    balance J i = balance J j := by
  obtain ⟨k,⟨hi,hj⟩,_⟩ := edge_unique_step J hL hp _ _ e
  have es := congrArg (offset J) hi
  rw [offset_yPow J hL hp,band_start_offset J hL hp i,band_start_offset J hL hp j] at es
  rw [bands_actual_endpoint J hL i,bands_actual_endpoint J hL j] at hj
  have et := congrArg (offset J) hj
  rw [offset_yPow J hL hp,band_end_offset J hL hp i,band_end_offset J hL hp j] at et
  unfold balance
  omega

private theorem no_five (hL : baseL ≤ J) (hp : J ≠ ⊤) (he : actualRgs J ∈ five) : False := by
  have known {e : List Nat} (h : actualRgs J=e) (i j : Fin 8)
      (r : tag e i.val = tag e j.val) : balance J i = balance J j := by
    apply exact_same_band_balance J hL hp i j
    apply (actualTag_iff J i j).1
    change tag (actualRgs J) i.val = tag (actualRgs J) j.val
    rw [h]
    exact r
  simp only [five,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h
  · have e01 := known h 0 1 (by decide)
    change 4*(0+vertexOffset J 0)-3*(-4+vertexOffset J 1) = 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) at e01
    have e45 := known h 4 5 (by decide)
    change 4*(2+vertexOffset J 0)-3*(-4+vertexOffset J 4) = 4*(0+vertexOffset J 4)-3*(1+vertexOffset J 1) at e45
    have e46 := known h 4 6 (by decide)
    change 4*(2+vertexOffset J 0)-3*(-4+vertexOffset J 4) = 4*(2+vertexOffset J 1)-3*(8+vertexOffset J 5) at e46
    have e47 := known h 4 7 (by decide)
    change 4*(2+vertexOffset J 0)-3*(-4+vertexOffset J 4) = 4*(0+vertexOffset J 5)-3*(-7+vertexOffset J 2) at e47
    have bad : 14*vertexOffset J 1-7*vertexOffset J 4-7*vertexOffset J 5=26 := by omega
    omega
  · have e01 := known h 0 1 (by decide)
    change 4*(0+vertexOffset J 0)-3*(-4+vertexOffset J 1) = 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) at e01
    have e24 := known h 2 4 (by decide)
    change 4*(0+vertexOffset J 2)-3*(0+vertexOffset J 3) = 4*(2+vertexOffset J 0)-3*(-4+vertexOffset J 4) at e24
    have e35 := known h 3 5 (by decide)
    change 4*(1+vertexOffset J 1)-3*(3+vertexOffset J 3) = 4*(0+vertexOffset J 4)-3*(1+vertexOffset J 1) at e35
    have bad : 14*vertexOffset J 1-7*vertexOffset J 2-7*vertexOffset J 4 = -6 := by omega
    omega
  · have e12 := known h 1 2 (by decide)
    change 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) = 4*(0+vertexOffset J 2)-3*(0+vertexOffset J 3) at e12
    have e03 := known h 0 3 (by decide)
    change 4*(0+vertexOffset J 0)-3*(-4+vertexOffset J 1) = 4*(1+vertexOffset J 1)-3*(3+vertexOffset J 3) at e03
    have e14 := known h 1 4 (by decide)
    change 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) = 4*(2+vertexOffset J 0)-3*(-4+vertexOffset J 4) at e14
    have e15 := known h 1 5 (by decide)
    change 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) = 4*(0+vertexOffset J 4)-3*(1+vertexOffset J 1) at e15
    have bad : -14*vertexOffset J 1+7*vertexOffset J 2+7*vertexOffset J 4=6 := by omega
    omega
  · have e12 := known h 1 2 (by decide)
    change 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) = 4*(0+vertexOffset J 2)-3*(0+vertexOffset J 3) at e12
    have e03 := known h 0 3 (by decide)
    change 4*(0+vertexOffset J 0)-3*(-4+vertexOffset J 1) = 4*(1+vertexOffset J 1)-3*(3+vertexOffset J 3) at e03
    have e14 := known h 1 4 (by decide)
    change 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) = 4*(2+vertexOffset J 0)-3*(-4+vertexOffset J 4) at e14
    have e15 := known h 1 5 (by decide)
    change 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) = 4*(0+vertexOffset J 4)-3*(1+vertexOffset J 1) at e15
    have bad : -14*vertexOffset J 1+7*vertexOffset J 2+7*vertexOffset J 4=6 := by omega
    omega
  · have e14 := known h 1 4 (by decide)
    change 4*(0+vertexOffset J 1)-3*(0+vertexOffset J 2) = 4*(2+vertexOffset J 0)-3*(-4+vertexOffset J 4) at e14
    have e25 := known h 2 5 (by decide)
    change 4*(0+vertexOffset J 2)-3*(0+vertexOffset J 3) = 4*(0+vertexOffset J 4)-3*(1+vertexOffset J 1) at e25
    have e26 := known h 2 6 (by decide)
    change 4*(0+vertexOffset J 2)-3*(0+vertexOffset J 3) = 4*(2+vertexOffset J 1)-3*(8+vertexOffset J 5) at e26
    have e07 := known h 0 7 (by decide)
    change 4*(0+vertexOffset J 0)-3*(-4+vertexOffset J 1) = 4*(0+vertexOffset J 5)-3*(-7+vertexOffset J 2) at e07
    have bad : -25*vertexOffset J 1+25*vertexOffset J 5 = -155 := by omega
    omega

theorem no_ABE_merger (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (hAB : vertexLine J 0=vertexLine J 1) (hAE : vertexLine J 0=vertexLine J 4) : False := by
  have baseMem : actualRgs J ∈ allPartitions.filter baseSlotPass :=
    List.mem_filter.mpr ⟨actualRgs_catalogue J,checker_actual_base J hL hp⟩
  rcases five_or_four_distinct (actualRgs J) baseMem with h|⟨f,inj⟩
  · exact no_five J hL hp h
  · have hl (i : Fin 6) : vertexLine J (srcIdx (outgoingBand i)) = vertexLine J 0 := by
      fin_cases i <;> first | rfl | exact hAB.symm | exact hAE.symm
    have distinct : Function.Injective (fun i : Fin 4 => bandEdge J (outgoingBand (f i))) := by
      intro i j e
      apply inj
      exact (actualTag_iff J _ _).2 e
    have hc := outgoing_capacity J hL hp (fun i : Fin 4 => outgoingBand (f i)) distinct
      (fun i j => (hl (f i)).trans (hl (f j)).symm)
    rw [Fintype.card_fin] at hc
    omega

end
open Lean in
run_cmd do
  for d in [``exact_same_band_balance,``no_ABE_merger] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartMergerThin
