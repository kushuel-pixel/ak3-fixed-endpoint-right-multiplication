import AK3RestartRefinedGeometry

namespace AK3.RestartThree
open AK3.Class31Orbit (fQuot fx fy f_relation)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartRefined AK3.RestartPorts AK3.RestartBands
noncomputable section

variable (J : Subgroup fQuot)

def BZero : Cos J := rightMove J fx (base J)
def BOne : Cos J := rightMove J fx (EZero J)
def BFour : Cos J := rightMove J fx (A6 J)

private theorem base_A :
    rightMove J (fy^(3:ℤ)) (coset J gA) = base J := by
  rw [rightMove_mk]
  change coset J (fy^(-3:ℤ)*fy^(3:ℤ)) = coset J 1
  rw [← zpow_add]
  rfl

theorem line_A3 : lineOf J (base J) = vertexLine J 0 := by
  rw [← base_A J]
  exact lineOf_yPow J _ 3

theorem line_A5 : lineOf J (A5 J) = vertexLine J 0 :=
  (lineOf_yPow J _ 2).trans (line_A3 J)

theorem line_A6 : lineOf J (A6 J) = vertexLine J 0 :=
  (lineOf_yPow J _ 3).trans (line_A3 J)

private theorem EZero_band : EZero J = bandStart J 5 := by
  have shift : fx*fy^(4:ℤ)=fy^(3:ℤ)*fx := by
    rw [← f_relation]
    group
  change rightMove J fx (rightMove J (fy^(2:ℤ)) (base J)) = coset J (gE * fy^(0:ℤ))
  simp only [rightMove_mk,zpow_zero,mul_one,one_mul]
  apply congrArg (coset J)
  unfold gE gA
  rw [mul_assoc (fy^(-3:ℤ)*fy^(2:ℤ)),shift]
  group

theorem line_E0 : lineOf J (EZero J) = vertexLine J 4 := by
  rw [EZero_band]
  exact band_start_line J 5

theorem BZero_at (hL : baseL ≤ J) : BZero J = coset J gB := by
  have st : rightMove J (fy^(3*1:ℤ)) (bandStart J 0) = base J := by
    change rightMove J (fy^(3:ℤ)) (coset J (gA * fy^(0:ℤ))) = base J
    simpa only [zpow_zero,mul_one] using base_A J
  unfold BZero
  rw [← st,source_target_shift,bands_actual_endpoint J hL 0]
  change rightMove J (fy^(4:ℤ)) (coset J (gB*fy^(-4:ℤ))) = coset J gB
  rw [rightMove_mk,mul_assoc,← zpow_add,show (-4:ℤ)+4=0 by decide,zpow_zero,mul_one]

theorem BOne_at (hL : baseL ≤ J) : BOne J = rightMove J (fy^(1:ℤ)) (BZero J) := by
  unfold BOne
  rw [EZero_band,bands_actual_endpoint J hL 5,BZero_at J hL,rightMove_mk]
  rfl

theorem BFour_at : BFour J = rightMove J (fy^(4:ℤ)) (BZero J) :=
  source_target_shift J (base J) 1

theorem line_B0 (hL : baseL ≤ J) : lineOf J (BZero J) = vertexLine J 1 := by
  rw [BZero_at J hL]
  rfl

theorem line_B1 (hL : baseL ≤ J) : lineOf J (BOne J) = vertexLine J 1 := by
  rw [BOne_at J hL]
  exact (lineOf_yPow J _ 1).trans (line_B0 J hL)

theorem line_B4 (hL : baseL ≤ J) : lineOf J (BFour J) = vertexLine J 1 := by
  rw [BFour_at J]
  exact (lineOf_yPow J _ 4).trans (line_B0 J hL)

end
open Lean in
run_cmd do
  for d in [``line_A3,``line_A5,``line_A6,``line_E0,``BZero_at,``BOne_at,``BFour_at,``line_B1,``line_B4] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartThree
