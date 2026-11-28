import AK3RestartFineGeometry

namespace AK3.RestartNearHeight
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine
noncomputable section
variable (J : Subgroup fQuot)

private theorem shift_eq {i j : Fin 6} {a b : ℤ} (h : point J i a = point J j b) (t : ℤ) :
    point J i (a+t) = point J j (b+t) := by
  have e := congrArg (rightMove J (fy^t)) h
  simpa only [point_shift] using e

private theorem same_line_no_eq (hL : baseL ≤ J) (hp : J ≠ ⊤) {i : Fin 6} {a b : ℤ}
    (e : point J i a = point J i b) : a=b := by
  have ee := congrArg (offset J) e
  rw [point_offset J hL hp,point_offset J hL hp] at ee
  omega

private theorem arrival_eq (hL : baseL ≤ J) {i j : Fin 10}
    (e : departure J i = departure J j) : arrival J i = arrival J j := by
  have ee := congrArg (rightMove J fx) e
  rw [atom_step J hL i,atom_step J hL j] at ee
  exact ee

theorem residue_one_impossible (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (a : departure J 3 = departure J 5) (b : departure J 6 = departure J 8) : False := by
  have e : point J 1 1 = point J 3 0 := arrival_eq J hL a
  have f : point J 3 (-5) = point J 2 (-7) := arrival_eq J hL b
  have c1 : point J 2 0 = point J 3 2 := (shift_eq J f 7).symm
  have c2 : point J 3 2 = point J 1 3 := (shift_eq J e 2).symm
  have c : point J 2 0 = point J 1 3 := c1.trans c2
  have h4 : rightMove J fx (point J 1 0) = point J 2 0 := atom_step J hL 4
  have h5 : rightMove J fx (point J 2 0) = point J 3 0 := atom_step J hL 5
  have shift := source_target_shift J (point J 1 0) 1
  rw [h4,point_shift,point_shift] at shift
  have h7 : rightMove J fx (point J 1 3) = point J 2 4 := shift
  have e7 : point J 2 4 = point J 1 7 := shift_eq J c 4
  have e1 : point J 1 1 = point J 1 7 := e.trans (h5.symm.trans
    ((congrArg (rightMove J fx) c).trans (h7.trans e7)))
  have bad := same_line_no_eq J hL hp e1
  omega

theorem residue_two_impossible (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (a : departure J 2 = departure J 8) (b : departure J 3 = departure J 7)
    (c : departure J 5 = departure J 9) : False := by
  have e : point J 4 0 = point J 2 (-7) := arrival_eq J hL a
  have f : point J 4 0 = point J 1 (-4) := b
  have g : point J 2 0 = point J 1 (-9) := c
  have h : point J 2 (-7) = point J 1 (-16) := by
    have e := shift_eq J g (-7)
    rwa [zero_add,show (-9:ℤ)+(-7)=-16 by decide] at e
  have ee := f.symm.trans (e.trans h)
  have bad := same_line_no_eq J hL hp ee
  omega

end
open Lean in
run_cmd do
  for d in [``residue_one_impossible,``residue_two_impossible] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
