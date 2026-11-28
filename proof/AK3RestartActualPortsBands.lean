import AK3RestartActualPortsLines
import Mathlib.Data.Fin.VecNotation

namespace AK3.RestartPorts
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartBands (baseL gA gB gC gD gE gF all_endpoints)
open AK3.RestartCoset
noncomputable section
variable (J : Subgroup fQuot)

def bandVertex : Fin 6 → fQuot := ![gA,gB,gC,gD,gE,gF]
def srcIdx : Fin 8 → Fin 6 := ![0,1,2,1,0,4,1,5]
def dstIdx : Fin 8 → Fin 6 := ![1,2,3,3,4,1,5,2]
def srcPhase : Fin 8 → ℤ := ![0,0,0,1,2,0,2,0]
def dstPhase : Fin 8 → ℤ := ![-4,0,0,3,-4,1,8,-7]

def bandStart (i : Fin 8) : Cos J := coset J (bandVertex (srcIdx i) * fy^(srcPhase i))
def bandEnd (i : Fin 8) : Cos J := coset J (bandVertex (dstIdx i) * fy^(dstPhase i))
def bandEdge (i : Fin 8) : Edges J := edgeOf J (bandStart J i)
def vertexLine (v : Fin 6) : Lines J := lineOf J (coset J (bandVertex v))
def vertexOffset (v : Fin 6) : ℤ := offset J (coset J (bandVertex v))

theorem bands_actual_endpoint (hL : baseL ≤ J) (i : Fin 8) :
    rightMove J fx (bandStart J i) = bandEnd J i := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := all_endpoints J hL
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem band_start_line (i : Fin 8) :
    lineOf J (bandStart J i) = vertexLine J (srcIdx i) :=
  lineOf_yPow J (coset J (bandVertex (srcIdx i))) (srcPhase i)

theorem band_end_line (i : Fin 8) :
    lineOf J (bandEnd J i) = vertexLine J (dstIdx i) :=
  lineOf_yPow J (coset J (bandVertex (dstIdx i))) (dstPhase i)

theorem band_start_offset (hL : baseL ≤ J) (hp : J ≠ ⊤) (i : Fin 8) :
    offset J (bandStart J i) = vertexOffset J (srcIdx i) + srcPhase i :=
  offset_yPow J hL hp (coset J (bandVertex (srcIdx i))) (srcPhase i)

theorem band_end_offset (hL : baseL ≤ J) (hp : J ≠ ⊤) (i : Fin 8) :
    offset J (bandEnd J i) = vertexOffset J (dstIdx i) + dstPhase i :=
  offset_yPow J hL hp (coset J (bandVertex (dstIdx i))) (dstPhase i)

theorem band_outgoing (hL : baseL ≤ J) (hp : J ≠ ⊤) (i j : Fin 8) :
    bandEdge J i = bandEdge J j ↔
      vertexLine J (srcIdx i) = vertexLine J (srcIdx j) ∧
        Int.ModEq 3 (srcPhase i + vertexOffset J (srcIdx i))
          (srcPhase j + vertexOffset J (srcIdx j)) := by
  unfold bandEdge
  rw [edge_outgoing_residue J hL hp,band_start_line,band_start_line,
      band_start_offset J hL hp,band_start_offset J hL hp]
  simp only [add_comm]

theorem band_incoming (hL : baseL ≤ J) (hp : J ≠ ⊤) (i j : Fin 8) :
    bandEdge J i = bandEdge J j ↔
      vertexLine J (dstIdx i) = vertexLine J (dstIdx j) ∧
        Int.ModEq 4 (dstPhase i + vertexOffset J (dstIdx i))
          (dstPhase j + vertexOffset J (dstIdx j)) := by
  unfold bandEdge
  rw [edge_incoming_residue J hL hp,bands_actual_endpoint J hL,bands_actual_endpoint J hL,
      band_end_line,band_end_line,band_end_offset J hL hp,band_end_offset J hL hp]
  simp only [add_comm]

end
open Lean in
run_cmd do
  for n in [``bands_actual_endpoint,``band_start_offset,``band_end_offset,
      ``band_outgoing,``band_incoming] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartPorts
