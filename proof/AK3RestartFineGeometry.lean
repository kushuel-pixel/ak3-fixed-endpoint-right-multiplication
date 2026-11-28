import AK3RestartActualPortsBands

namespace AK3.RestartFine
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts
noncomputable section
variable (J : Subgroup fQuot)

def point (v : Fin 6) (a : ℤ) : Cos J := coset J (bandVertex v * fy^a)

theorem point_shift (v : Fin 6) (a b : ℤ) :
    rightMove J (fy^b) (point J v a) = point J v (a+b) := by
  simp only [point,rightMove_mk,zpow_add,mul_assoc]

private theorem stepShift (hL : baseL ≤ J) (i : Fin 8) (k : ℤ) :
    rightMove J fx (point J (srcIdx i) (srcPhase i+3*k)) =
      point J (dstIdx i) (dstPhase i+4*k) := by
  rw [← point_shift J (srcIdx i) (srcPhase i) (3*k),
    ← point_shift J (dstIdx i) (dstPhase i) (4*k),source_target_shift]
  exact congrArg (rightMove J (fy^(4*k))) (bands_actual_endpoint J hL i)

def depLine : Fin 10 → Fin 6 := ![0,0,0,4,1,2,1,1,5,1]
def depTime : Fin 10 → ℤ := ![6,3,5,0,0,0,-5,-4,0,-9]
def arrLine : Fin 10 → Fin 6 := ![1,1,4,1,2,3,3,5,2,2]
def arrTime : Fin 10 → ℤ := ![4,0,0,1,0,0,-5,0,-7,-12]
def departure (i : Fin 10) : Cos J := point J (depLine i) (depTime i)
def arrival (i : Fin 10) : Cos J := point J (arrLine i) (arrTime i)

private theorem atom_step_last (hL : baseL ≤ J) :
    rightMove J fx (departure J 9) = arrival J 9 := by
  have hi : srcIdx (1 : Fin 8) = (1 : Fin 6) := rfl
  have hj : dstIdx (1 : Fin 8) = (2 : Fin 6) := rfl
  have ha : srcPhase (1 : Fin 8)+3*(-3:ℤ) = -9 := by decide
  have hb : dstPhase (1 : Fin 8)+4*(-3:ℤ) = -12 := by decide
  have e := stepShift J hL 1 (-3)
  rw [hi,hj,ha,hb] at e
  change rightMove J fx (point J 1 (-9)) = point J 2 (-12)
  exact e

theorem atom_step (hL : baseL ≤ J) (i : Fin 10) :
    rightMove J fx (departure J i) = arrival J i := by
  fin_cases i
  · exact stepShift J hL 0 2
  · exact stepShift J hL 0 1
  · exact stepShift J hL 4 1
  · exact stepShift J hL 5 0
  · exact stepShift J hL 1 0
  · exact stepShift J hL 2 0
  · exact stepShift J hL 3 (-2)
  · exact stepShift J hL 6 (-2)
  · exact stepShift J hL 7 0
  · exact atom_step_last J hL

theorem point_offset (hL : baseL ≤ J) (hp : J ≠ ⊤) (v : Fin 6) (a : ℤ) :
    offset J (point J v a) = vertexOffset J v + a := by
  have e := offset_yPow J hL hp (point J v 0) a
  rw [point_shift,zero_add] at e
  simpa only [point,vertexOffset,zpow_zero,mul_one] using e

theorem equal_points_equal_signatures (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (i j : Fin 10) (e : departure J i = departure J j) :
    vertexOffset J (depLine i) + depTime i = vertexOffset J (depLine j) + depTime j ∧
    vertexOffset J (arrLine i) + arrTime i = vertexOffset J (arrLine j) + arrTime j := by
  have b := congrArg (rightMove J fx) e
  rw [atom_step J hL i,atom_step J hL j] at b
  refine ⟨?_,?_⟩
  · have a := congrArg (offset J) e
    simpa only [departure,point_offset J hL hp] using a
  · have a := congrArg (offset J) b
    simpa only [arrival,point_offset J hL hp] using a

end
open Lean in
run_cmd do
  for d in [``point_shift,``atom_step,``equal_points_equal_signatures] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine
