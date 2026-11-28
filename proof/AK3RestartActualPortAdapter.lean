import AK3RestartActualRgs
import AK3RestartSlotPortAdapter

namespace AK3.RestartPorts
open AK3.Class31Orbit (fQuot)
open AK3.RestartBands (baseL)
open AK3.RestartSlots
noncomputable section
variable (J : Subgroup fQuot)

def checkerLine (i : ℕ) : ℕ := if h : i<6 then lineCode J ⟨i,h⟩ else 0
def checkerOffset (i : ℕ) : ℤ := if h : i<6 then vertexOffset J ⟨i,h⟩ else 0

theorem band_table_correspondence (a : Fin 8) :
    bandLine 0 a.val = (srcIdx a).val ∧ bandLine 1 a.val = (dstIdx a).val ∧
    bandPhase 0 a.val = srcPhase a ∧ bandPhase 1 a.val = dstPhase a := by
  fin_cases a <;> decide +kernel

theorem checker_outgoing (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    PortModel 3 0 (actualRgs J) (checkerLine J) (checkerOffset J) := by
  intro a ha b hb
  let i : Fin 8 := ⟨a,ha⟩
  let j : Fin 8 := ⟨b,hb⟩
  change actualTag J i = actualTag J j ↔
    checkerLine J (bandLine 0 i.val) = checkerLine J (bandLine 0 j.val) ∧
      Int.ModEq 3 (slotValue 0 (checkerOffset J) i.val) (slotValue 0 (checkerOffset J) j.val)
  have hI := band_table_correspondence i
  have hJ := band_table_correspondence j
  unfold slotValue
  rw [hI.1,hJ.1,hI.2.2.1,hJ.2.2.1]
  simp only [checkerLine,checkerOffset,dite_eq_left (srcIdx i).isLt,dite_eq_left (srcIdx j).isLt]
  change actualTag J i = actualTag J j ↔
    lineCode J (srcIdx i) = lineCode J (srcIdx j) ∧
      Int.ModEq 3 (srcPhase i + vertexOffset J (srcIdx i))
        (srcPhase j + vertexOffset J (srcIdx j))
  rw [actualTag_iff,lineCode_iff]
  exact band_outgoing J hL hp i j

theorem checker_incoming (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    PortModel 4 1 (actualRgs J) (checkerLine J) (checkerOffset J) := by
  intro a ha b hb
  let i : Fin 8 := ⟨a,ha⟩
  let j : Fin 8 := ⟨b,hb⟩
  change actualTag J i = actualTag J j ↔
    checkerLine J (bandLine 1 i.val) = checkerLine J (bandLine 1 j.val) ∧
      Int.ModEq 4 (slotValue 1 (checkerOffset J) i.val) (slotValue 1 (checkerOffset J) j.val)
  have hI := band_table_correspondence i
  have hJ := band_table_correspondence j
  unfold slotValue
  rw [hI.2.1,hJ.2.1,hI.2.2.2,hJ.2.2.2]
  simp only [checkerLine,checkerOffset,dite_eq_left (dstIdx i).isLt,dite_eq_left (dstIdx j).isLt]
  change actualTag J i = actualTag J j ↔
    lineCode J (dstIdx i) = lineCode J (dstIdx j) ∧
      Int.ModEq 4 (dstPhase i + vertexOffset J (dstIdx i))
        (dstPhase j + vertexOffset J (dstIdx j))
  rw [actualTag_iff,lineCode_iff]
  exact band_incoming J hL hp i j

theorem checker_actual_base (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    baseSlotPass (actualRgs J) = true :=
  baseSlotPass_sound (checker_outgoing J hL hp) (checker_incoming J hL hp)

end
open Lean in
run_cmd do
  for n in [``band_table_correspondence,``checker_outgoing,``checker_incoming,``checker_actual_base] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartPorts
