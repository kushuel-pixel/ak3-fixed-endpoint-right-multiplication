import AK3RestartFineGeometry

namespace AK3.RestartLastTwo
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


private theorem sx {i j : Fin 6} {a b : ℤ}
    (h : rightMove J fx (point J i a) = point J j b) (k : ℤ) :
    rightMove J fx (point J i (a+3*k)) = point J j (b+4*k) := by
  rw [← point_shift J i a (3*k),← point_shift J j b (4*k),source_target_shift,h]

private theorem xinj {q r : Cos J} (h : rightMove J fx q = rightMove J fx r) : q=r :=
  (rightPerm J fx).injective h

private theorem bx (hL : baseL ≤ J) :
    rightMove J fx (point J 1 0) = point J 2 0 := atom_step J hL 4
private theorem cx (hL : baseL ≤ J) :
    rightMove J fx (point J 2 0) = point J 3 0 := atom_step J hL 5
private theorem ax5 (hL : baseL ≤ J) :
    rightMove J fx (point J 0 5) = point J 4 0 := atom_step J hL 2
private theorem ex (hL : baseL ≤ J) :
    rightMove J fx (point J 4 0) = point J 1 1 := atom_step J hL 3

theorem ne_ab (hL : baseL ≤ J) (hp : J ≠ ⊤) : departure J 0 ≠ departure J 1 := by
  intro e
  have h : point J 0 6 = point J 0 3 := e
  have t := same_line_no_eq J hL hp h
  omega

theorem ne_ce (hL : baseL ≤ J) (hp : J ≠ ⊤) : departure J 4 ≠ departure J 6 := by
  intro e
  have h : point J 1 0 = point J 1 (-5) := e
  have t := same_line_no_eq J hL hp h
  omega

theorem ne_de (hL : baseL ≤ J) (hp : J ≠ ⊤) : departure J 5 ≠ departure J 6 := by
  intro e
  have h : point J 3 0 = point J 3 (-5) := arrival_eq J hL e
  have t := same_line_no_eq J hL hp h
  omega

theorem ne_ae (hL : baseL ≤ J) (hp : J ≠ ⊤) : departure J 0 ≠ departure J 6 := by
  intro e
  have d : point J 0 6 = point J 1 (-5) := e
  have a : point J 1 4 = point J 3 (-5) := arrival_eq J hL e
  have d' : point J 0 5 = point J 1 (-6) := by
    have h := shift_eq J d (-1)
    rwa [show (6:ℤ)+(-1)=5 by decide,show (-5:ℤ)+(-1)= -6 by decide] at h
  have a' : point J 1 1 = point J 3 (-8) := by
    have h := shift_eq J a (-3)
    rwa [show (4:ℤ)+(-3)=1 by decide,show (-5:ℤ)+(-3)= -8 by decide] at h
  have b' : rightMove J fx (point J 1 (-6)) = point J 2 (-8) := by
    have h := sx J (bx J hL) (-2)
    rwa [zero_add,zero_add,show (3:ℤ)*(-2)= -6 by decide,show (4:ℤ)*(-2)= -8 by decide] at h
  have c' : rightMove J fx (point J 2 (-6)) = point J 3 (-8) := by
    have h := sx J (cx J hL) (-2)
    rwa [zero_add,zero_add,show (3:ℤ)*(-2)= -6 by decide,show (4:ℤ)*(-2)= -8 by decide] at h
  have e₀ : point J 4 0 = point J 2 (-8) :=
    (ax5 J hL).symm.trans ((congrArg (rightMove J fx) d').trans b')
  have e₁ : point J 4 0 = point J 2 (-6) :=
    xinj J ((ex J hL).trans (a'.trans c'.symm))
  have t := same_line_no_eq J hL hp (e₀.symm.trans e₁)
  omega

theorem ne_be (hL : baseL ≤ J) (hp : J ≠ ⊤) : departure J 1 ≠ departure J 6 := by
  intro e
  have d : point J 0 3 = point J 1 (-5) := e
  have a : point J 1 0 = point J 3 (-5) := arrival_eq J hL e
  have d' : point J 0 5 = point J 1 (-3) := by
    have h := shift_eq J d 2
    rwa [show (3:ℤ)+2=5 by decide,show (-5:ℤ)+2= -3 by decide] at h
  have a' : point J 1 1 = point J 3 (-4) := by
    have h := shift_eq J a 1
    rwa [zero_add,show (-5:ℤ)+1= -4 by decide] at h
  have b' : rightMove J fx (point J 1 (-3)) = point J 2 (-4) := by
    have h := sx J (bx J hL) (-1)
    rwa [zero_add,zero_add,mul_neg_one,mul_neg_one] at h
  have c' : rightMove J fx (point J 2 (-3)) = point J 3 (-4) := by
    have h := sx J (cx J hL) (-1)
    rwa [zero_add,zero_add,mul_neg_one,mul_neg_one] at h
  have e₀ : point J 4 0 = point J 2 (-4) :=
    (ax5 J hL).symm.trans ((congrArg (rightMove J fx) d').trans b')
  have e₁ : point J 4 0 = point J 2 (-3) :=
    xinj J ((ex J hL).trans (a'.trans c'.symm))
  have t := same_line_no_eq J hL hp (e₀.symm.trans e₁)
  omega

theorem ne_cb (hL : baseL ≤ J) (hp : J ≠ ⊤) : departure J 4 ≠ departure J 1 := by
  intro e
  have d : point J 1 0 = point J 0 3 := e
  have a : point J 2 0 = point J 1 0 := arrival_eq J hL e
  have d' : point J 0 5 = point J 1 2 := by
    have h := shift_eq J d.symm 2
    rwa [show (3:ℤ)+2=5 by decide,zero_add] at h
  have a' : point J 2 1 = point J 1 1 := by
    have h := shift_eq J a 1
    rwa [zero_add] at h
  have h₆ : rightMove J fx (point J 1 2) = point J 5 8 := bands_actual_endpoint J hL 6
  have f0 : rightMove J fx (point J 5 0) = point J 2 (-7) := atom_step J hL 8
  have f6 : rightMove J fx (point J 5 6) = point J 2 1 := by
    have h := sx J f0 2
    rwa [zero_add,show (3:ℤ)*2=6 by decide,show (-7:ℤ)+4*2=1 by decide] at h
  have e₀ : point J 4 0 = point J 5 8 :=
    (ax5 J hL).symm.trans ((congrArg (rightMove J fx) d').trans h₆)
  have e₁ : point J 4 0 = point J 5 6 :=
    xinj J ((ex J hL).trans (a'.symm.trans f6.symm))
  have t := same_line_no_eq J hL hp (e₀.symm.trans e₁)
  omega

theorem ne_ca (hL : baseL ≤ J) (hp : J ≠ ⊤) : departure J 4 ≠ departure J 0 := by
  intro e
  have a : point J 2 0 = point J 1 4 := arrival_eq J hL e
  have a' : point J 2 (-3) = point J 1 1 := by
    have h := shift_eq J a (-3)
    rwa [zero_add,show (4:ℤ)+(-3)=1 by decide] at h
  have c' : rightMove J fx (point J 2 (-3)) = point J 3 (-4) := by
    have h := sx J (cx J hL) (-1)
    rwa [zero_add,zero_add,mul_neg_one,mul_neg_one] at h
  have b' : rightMove J fx (point J 1 1) = point J 3 3 := bands_actual_endpoint J hL 3
  have t := same_line_no_eq J hL hp (c'.symm.trans ((congrArg (rightMove J fx) a').trans b'))
  omega

end
open Lean in
run_cmd do
  for d in [``ne_ab,``ne_ce,``ne_de,``ne_ae,``ne_be,``ne_cb,``ne_ca] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartLastTwo
