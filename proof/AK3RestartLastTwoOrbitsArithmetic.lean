import AK3RestartLastTwoGeometry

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


private theorem final0 (r k u t d : ℤ) (hr : r=1+3*k)
    (hb : 8+d-k-r=3*u) (he : r+1=t+4*u) (ht : (t=3 ∧ d=0) ∨ (t=6 ∧ d=4)) : False := by
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem final1 (r u d : ℤ)
    (he : r+1=r+d+(3+4*u)) (hd : d=0 ∨ d=4) : False := by
  rcases hd with rfl | rfl <;> omega

private theorem final2 (r k u : ℤ) (he : r+1=r-4+4*(k+1+u)) : False := by omega

theorem ab_line_separate_arithmetic (hL : baseL ≤ J) (hp : J ≠ ⊤) (t δ : ℤ)
    (ht : (t=3 ∧ δ=0) ∨ (t=6 ∧ δ=4))
    (hC : point J 2 0=point J 0 t) (hD : point J 3 0=point J 1 δ) :
    vertexLine J 0 ≠ vertexLine J 1 := by
  intro hl
  have eLine : lineOf J (point J 0 0) = lineOf J (point J 1 0) := by
    simpa only [point,vertexLine,zpow_zero,mul_one] using hl
  obtain ⟨r,hr⟩ := (lineOf_eq J _ _).1 eLine
  rw [point_shift,zero_add] at hr
  have hB : point J 1 0 = point J 0 r := hr.symm
  have pb (i : ℤ) : point J 1 i = point J 0 (r+i) := by
    have e := shift_eq J hB i
    rwa [zero_add] at e
  have pc (i : ℤ) : point J 2 i = point J 0 (t+i) := by
    have e := shift_eq J hC i
    rwa [zero_add] at e
  have pd0 : point J 3 0 = point J 0 (r+δ) := hD.trans (pb δ)
  have pd (i : ℤ) : point J 3 i = point J 0 (r+δ+i) := by
    have e := shift_eq J pd0 i
    rwa [zero_add] at e
  have xA : rightMove J fx (point J 0 0)=point J 1 (-4) := bands_actual_endpoint J hL 0
  have xA' (k : ℤ) : rightMove J fx (point J 0 (3*k))=point J 0 (r-4+4*k) := by
    have e := sx J xA k
    rwa [zero_add,pb,show r+(-4+4*k)=r-4+4*k by ring] at e
  have xB : rightMove J fx (point J 1 0)=point J 2 0 := atom_step J hL 4
  have xB1 : rightMove J fx (point J 1 1)=point J 3 3 := bands_actual_endpoint J hL 3
  by_cases m0 : r%3=0
  · let k := r/3
    have hr3 : r=3*k := by dsimp only [k]; omega
    have xAr : rightMove J fx (point J 0 r)=point J 0 (r-4+4*k) := by
      have e := xA' k
      rwa [← hr3] at e
    have e := same_line_no_eq J hL hp (hC.symm.trans
      (xB.symm.trans ((congrArg (rightMove J fx) hB).trans xAr)))
    rcases ht with ⟨ht,_⟩ | ⟨ht,_⟩
    · have h3 : r=3 := by omega
      have eb : departure J 4 = departure J 1 := by
        rw [h3] at hB
        exact hB
      exact ne_cb J hL hp eb
    · omega
  by_cases m2 : r%3=2
  · let k := (r+1)/3
    have hx : r+1=3*k := by dsimp only [k]; omega
    have hbx : point J 1 1 = point J 0 (3*k) := by rw [← hx]; exact pb 1
    have e := same_line_no_eq J hL hp ((pd 3).symm.trans
      (xB1.symm.trans ((congrArg (rightMove J fx) hbx).trans (xA' k))))
    rcases ht with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  let k := (r-1)/3
  have hr1 : r=1+3*k := by dsimp only [k]; omega
  have xA2 : rightMove J fx (point J 0 2)=point J 4 (-4) := bands_actual_endpoint J hL 4
  have B1s : point J 1 1=point J 0 (2+3*k) := by
    rw [show (2:ℤ)+3*k=r+1 by omega]
    exact pb 1
  have E4 : point J 4 (-4+4*k)=point J 0 (r+δ+3) :=
    (sx J xA2 k).symm.trans
      ((congrArg (rightMove J fx) B1s).symm.trans (xB1.trans (pd 3)))
  have E0 : point J 4 0=point J 0 (8+δ-k) := by
    have ee := shift_eq J E4 (4-4*k)
    rwa [show (-4:ℤ)+4*k+(4-4*k)=0 by ring,
         show r+δ+3+(4-4*k)=8+δ-k by omega] at ee
  let b := 8+δ-k-r
  have ha : 8+δ-k = r+b := by dsimp only [b]; ring
  have xE : rightMove J fx (point J 4 0) = point J 1 1 := atom_step J hL 3
  have xTarget : rightMove J fx (point J 0 (8+δ-k)) = point J 0 (r+1) :=
    (congrArg (rightMove J fx) E0).symm.trans (xE.trans (pb 1))
  by_cases m0 : b%3=0
  · let u := b/3
    have b3 : b=3*u := by dsimp only [u]; omega
    have hx := sx J xB u
    rw [zero_add,zero_add,pb,pc] at hx
    have hax : r+3*u = 8+δ-k := by rw [← b3,← ha]
    rw [hax] at hx
    have e := same_line_no_eq J hL hp (xTarget.symm.trans hx)
    exact final0 r k u t δ hr1 b3 e ht
  by_cases m1 : b%3=1
  · let u := (b-1)/3
    have b3 : b=1+3*u := by dsimp only [u]; omega
    have hx := sx J xB1 u
    rw [pb,pd] at hx
    have hax : r+(1+3*u) = 8+δ-k := by rw [← b3,← ha]
    rw [hax] at hx
    have e := same_line_no_eq J hL hp (xTarget.symm.trans hx)
    exact final1 r u δ e (ht.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
  · let u := (b-2)/3
    have b3 : b=2+3*u := by dsimp only [u]; omega
    have hax : 3*(k+1+u) = 8+δ-k := by dsimp only [b] at b3; omega
    have hx := xA' (k+1+u)
    rw [hax] at hx
    exact final2 r k u (same_line_no_eq J hL hp (xTarget.symm.trans hx))

theorem plus_ab_separate_arithmetic (hL : baseL ≤ J) (hp : J ≠ ⊤) (h : departure J 5=departure J 1) :
    vertexLine J 0 ≠ vertexLine J 1 :=
  ab_line_separate_arithmetic J hL hp 3 0 (Or.inl ⟨rfl,rfl⟩) h (arrival_eq J hL h)

theorem minus_ab_separate_arithmetic (hL : baseL ≤ J) (hp : J ≠ ⊤) (h : departure J 5=departure J 0) :
    vertexLine J 0 ≠ vertexLine J 1 :=
  ab_line_separate_arithmetic J hL hp 6 4 (Or.inr ⟨rfl,rfl⟩) h (arrival_eq J hL h)

end
open Lean in
run_cmd do
  for d in [``plus_ab_separate_arithmetic,``minus_ab_separate_arithmetic] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartLastTwo
