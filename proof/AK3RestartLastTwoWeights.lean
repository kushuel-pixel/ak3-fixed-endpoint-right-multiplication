import AK3RestartFineGeometry
import AK3RestartLastTwoAffineLabels

namespace AK3.RestartLastTwo.Weights
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine
open AK3.RestartLastTwo.AffineLabels
noncomputable section
variable (J : Subgroup fQuot)

def atom (i : Fin 11) : Cos J :=
  if h : i.val<10 then departure J ⟨i.val,h⟩ else point J 0 0

def value (plus : Bool) (i : Fin 11) : Equiv.Perm ℤ :=
  if i=(if plus then 0 else 1) then reflect else
  if i=4 then translate else if i=6 then reflect*translate else
  if i=3 ∧ plus = false then reflect else 1

def weight (plus : Bool) (z : Cos J) : Equiv.Perm ℤ := by
  classical
  exact if z=atom J (if plus then 0 else 1) then reflect else
    if z=atom J 4 then translate else if z=atom J 6 then reflect*translate else
    if plus = false ∧ z=atom J 3 then reflect else 1

private theorem shift_eq {i j : Fin 6} {a b : ℤ} (h : point J i a = point J j b) (t : ℤ) :
    point J i (a+t) = point J j (b+t) := by
  have e := congrArg (rightMove J (fy^t)) h
  simpa only [point_shift] using e

private theorem point_line (i : Fin 6) (t : ℤ) :
    lineOf J (point J i t) = vertexLine J i := by
  have e := lineOf_yPow J (point J i 0) t
  rw [point_shift,zero_add] at e
  simpa only [point,vertexLine,zpow_zero,mul_one] using e

private theorem same_time (hL : baseL ≤ J) (hp : J ≠ ⊤) {i : Fin 6} {a b : ℤ}
    (e : point J i a = point J i b) : a=b := by
  have ee := congrArg (offset J) e
  rw [point_offset J hL hp,point_offset J hL hp] at ee
  omega

theorem exact_values (hL : baseL ≤ J) (hp : J ≠ ⊤) (disj : vertexLine J 0 ≠ vertexLine J 1)
    (plus : Bool) (d : departure J 5 = departure J (if plus then 1 else 0)) (i : Fin 11) :
    weight J plus (atom J i) = value plus i := by
  classical
  let t : ℤ := if plus then 3 else 6
  let δ : ℤ := if plus then 0 else 4
  have c0 : point J 2 0 = point J 0 t := by
    cases plus <;> exact d
  have d0 : point J 3 0 = point J 1 δ := by
    have e := congrArg (rightMove J fx) d
    rw [atom_step J hL 5,atom_step J hL] at e
    cases plus <;> exact e
  have cP (r : ℤ) : point J 2 r = point J 0 (t+r) := by
    have e := shift_eq J c0 r
    rwa [zero_add] at e
  have dP (r : ℤ) : point J 3 r = point J 1 (δ+r) := by
    have e := shift_eq J d0 r
    rwa [zero_add] at e
  have dis (a b : ℤ) (h : point J 0 a = point J 1 b) : False :=
    disj ((point_line J 0 a).symm.trans ((congrArg (lineOf J) h).trans (point_line J 1 b)))
  have time {v : Fin 6} {a b : ℤ} (h : point J v a = point J v b) : a=b :=
    same_time J hL hp h
  have ax0 : rightMove J fx (point J 0 0) = point J 1 (-4) := bands_actual_endpoint J hL 0
  have bx1 : rightMove J fx (point J 1 1) = point J 3 3 := bands_actual_endpoint J hL 3
  have arr {u v : Fin 10} (h : atom J ⟨u.val,by omega⟩ = atom J ⟨v.val,by omega⟩) :
      arrival J u = arrival J v := by
    have hd : departure J u = departure J v := by
      simpa only [atom,dite_eq_left u.isLt,dite_eq_left v.isLt] using h
    have e := congrArg (rightMove J fx) hd
    rwa [atom_step J hL,atom_step J hL] at e
  have g_f : atom J 3 ≠ atom J 2 := by
    intro h
    have e : point J 1 1 = point J 4 0 := arr (u:=3) (v:=2) h
    have z := congrArg (rightMove J fx) e
    rw [bx1,show rightMove J fx (point J 4 0) = point J 1 1 from atom_step J hL 3,dP] at z
    have tt := time z
    cases plus <;> dsimp [δ] at tt <;> omega
  have g_i : atom J 3 ≠ atom J 7 := by
    intro h
    have e : point J 1 1 = point J 5 0 := arr (u:=3) (v:=7) h
    have z := congrArg (rightMove J fx) e
    rw [bx1,show rightMove J fx (point J 5 0) = point J 2 (-7) from atom_step J hL 8,dP,cP] at z
    exact dis _ _ z.symm
  have g_zero : atom J 3 ≠ atom J 10 := by
    intro h
    change point J 4 0 = point J 0 0 at h
    have e := congrArg (rightMove J fx) h
    rw [show rightMove J fx (point J 4 0) = point J 1 1 from atom_step J hL 3,ax0] at e
    have tt := time e
    omega
  cases plus
  · have t_eq : t = 6 := rfl
    have d_eq : δ = 4 := rfl
    simp only [t_eq] at cP
    simp only [d_eq] at dP
    have h0_1_m : atom J 0 ≠ atom J 1 := by intro eq; have h := time (v:=0) (a:=(6)) (b:=(3)) eq; omega
    have h0_4_m : atom J 0 ≠ atom J 4 := fun eq => dis (6) (0) eq
    have h0_6_m : atom J 0 ≠ atom J 6 := fun eq => dis (6) (-5) eq
    have h0_3_m : atom J 0 ≠ atom J 3 := by
      intro eq
      have h : point J 1 (4) = point J 1 (1) := arr (u:=0) (v:=3) eq
      change point J 1 (4) = point J 1 (1) at h
      have hh := time h
      omega
    have h2_1_m : atom J 2 ≠ atom J 1 := by intro eq; have h := time (v:=0) (a:=(5)) (b:=(3)) eq; omega
    have h2_4_m : atom J 2 ≠ atom J 4 := fun eq => dis (5) (0) eq
    have h2_6_m : atom J 2 ≠ atom J 6 := fun eq => dis (5) (-5) eq
    have h2_3_m : atom J 2 ≠ atom J 3 := Ne.symm g_f
    have h3_1_m : atom J 3 ≠ atom J 1 := by
      intro eq
      have h : point J 1 (1) = point J 1 (0) := arr (u:=3) (v:=1) eq
      change point J 1 (1) = point J 1 (0) at h
      have hh := time h
      omega
    have h3_4_m : atom J 3 ≠ atom J 4 := by
      intro eq
      have h : point J 1 (1) = point J 2 (0) := arr (u:=3) (v:=4) eq
      rw [cP] at h
      change point J 1 (1) = point J 0 (6) at h
      exact dis _ _ h.symm
    have h3_6_m : atom J 3 ≠ atom J 6 := by
      intro eq
      have h : point J 1 (1) = point J 3 (-5) := arr (u:=3) (v:=6) eq
      rw [dP] at h
      change point J 1 (1) = point J 1 (-1) at h
      have hh := time h
      omega
    have h4_1_m : atom J 4 ≠ atom J 1 := fun eq => dis (3) (0) eq.symm
    have h6_1_m : atom J 6 ≠ atom J 1 := fun eq => dis (3) (-5) eq.symm
    have h6_4_m : atom J 6 ≠ atom J 4 := by intro eq; have h := time (v:=1) (a:=(-5)) (b:=(0)) eq; omega
    have h7_1_m : atom J 7 ≠ atom J 1 := fun eq => dis (3) (-4) eq.symm
    have h7_4_m : atom J 7 ≠ atom J 4 := by intro eq; have h := time (v:=1) (a:=(-4)) (b:=(0)) eq; omega
    have h7_6_m : atom J 7 ≠ atom J 6 := by intro eq; have h := time (v:=1) (a:=(-4)) (b:=(-5)) eq; omega
    have h7_3_m : atom J 7 ≠ atom J 3 := Ne.symm g_i
    have h8_1_m : atom J 8 ≠ atom J 1 := by
      intro eq
      have h : point J 2 (-7) = point J 1 (0) := arr (u:=8) (v:=1) eq
      rw [cP] at h
      change point J 0 (-1) = point J 1 (0) at h
      exact dis _ _ h
    have h8_4_m : atom J 8 ≠ atom J 4 := by
      intro eq
      have h : point J 2 (-7) = point J 2 (0) := arr (u:=8) (v:=4) eq
      rw [cP,cP] at h
      change point J 0 (-1) = point J 0 (6) at h
      have hh := time h
      omega
    have h8_6_m : atom J 8 ≠ atom J 6 := by
      intro eq
      have h : point J 2 (-7) = point J 3 (-5) := arr (u:=8) (v:=6) eq
      rw [cP,dP] at h
      change point J 0 (-1) = point J 1 (-1) at h
      exact dis _ _ h
    have h8_3_m : atom J 8 ≠ atom J 3 := by
      intro eq
      have h : point J 2 (-7) = point J 1 (1) := arr (u:=8) (v:=3) eq
      rw [cP] at h
      change point J 0 (-1) = point J 1 (1) at h
      exact dis _ _ h
    have h9_1_m : atom J 9 ≠ atom J 1 := fun eq => dis (3) (-9) eq.symm
    have h9_4_m : atom J 9 ≠ atom J 4 := by intro eq; have h := time (v:=1) (a:=(-9)) (b:=(0)) eq; omega
    have h9_6_m : atom J 9 ≠ atom J 6 := by intro eq; have h := time (v:=1) (a:=(-9)) (b:=(-5)) eq; omega
    have h9_3_m : atom J 9 ≠ atom J 3 := by
      intro eq
      have h : point J 2 (-12) = point J 1 (1) := arr (u:=9) (v:=3) eq
      rw [cP] at h
      change point J 0 (-6) = point J 1 (1) at h
      exact dis _ _ h
    have h10_1_m : atom J 10 ≠ atom J 1 := by intro eq; have h := time (v:=0) (a:=(0)) (b:=(3)) eq; omega
    have h10_4_m : atom J 10 ≠ atom J 4 := fun eq => dis (0) (0) eq
    have h10_6_m : atom J 10 ≠ atom J 6 := fun eq => dis (0) (-5) eq
    have h10_3_m : atom J 10 ≠ atom J 3 := Ne.symm g_zero
    fin_cases i
    · simp [weight,value,h0_1_m,h0_4_m,h0_6_m,h0_3_m]
    · simp [weight,value]
    · simp [weight,value,h2_1_m,h2_4_m,h2_6_m,h2_3_m]
    · simp [weight,value,h3_1_m,h3_4_m,h3_6_m]
    · simp [weight,value,h4_1_m]
    · have e : atom J 5 = atom J 0 := d
      change weight J false (atom J 5) = value false 5
      rw [e]
      simp [weight,value,h0_1_m,h0_4_m,h0_6_m,h0_3_m]
    · simp [weight,value,h6_1_m,h6_4_m]
    · simp [weight,value,h7_1_m,h7_4_m,h7_6_m,h7_3_m]
    · simp [weight,value,h8_1_m,h8_4_m,h8_6_m,h8_3_m]
    · simp [weight,value,h9_1_m,h9_4_m,h9_6_m,h9_3_m]
    · simp [weight,value,h10_1_m,h10_4_m,h10_6_m,h10_3_m]
  · have t_eq : t = 3 := rfl
    have d_eq : δ = 0 := rfl
    simp only [t_eq] at cP
    simp only [d_eq] at dP
    have h1_0_p : atom J 1 ≠ atom J 0 := by intro eq; have h := time (v:=0) (a:=(3)) (b:=(6)) eq; omega
    have h1_4_p : atom J 1 ≠ atom J 4 := fun eq => dis (3) (0) eq
    have h1_6_p : atom J 1 ≠ atom J 6 := fun eq => dis (3) (-5) eq
    have h2_0_p : atom J 2 ≠ atom J 0 := by intro eq; have h := time (v:=0) (a:=(5)) (b:=(6)) eq; omega
    have h2_4_p : atom J 2 ≠ atom J 4 := fun eq => dis (5) (0) eq
    have h2_6_p : atom J 2 ≠ atom J 6 := fun eq => dis (5) (-5) eq
    have h3_0_p : atom J 3 ≠ atom J 0 := by
      intro eq
      have h : point J 1 (1) = point J 1 (4) := arr (u:=3) (v:=0) eq
      change point J 1 (1) = point J 1 (4) at h
      have hh := time h
      omega
    have h3_4_p : atom J 3 ≠ atom J 4 := by
      intro eq
      have h : point J 1 (1) = point J 2 (0) := arr (u:=3) (v:=4) eq
      rw [cP] at h
      change point J 1 (1) = point J 0 (3) at h
      exact dis _ _ h.symm
    have h3_6_p : atom J 3 ≠ atom J 6 := by
      intro eq
      have h : point J 1 (1) = point J 3 (-5) := arr (u:=3) (v:=6) eq
      rw [dP] at h
      change point J 1 (1) = point J 1 (-5) at h
      have hh := time h
      omega
    have h4_0_p : atom J 4 ≠ atom J 0 := fun eq => dis (6) (0) eq.symm
    have h6_0_p : atom J 6 ≠ atom J 0 := fun eq => dis (6) (-5) eq.symm
    have h6_4_p : atom J 6 ≠ atom J 4 := by intro eq; have h := time (v:=1) (a:=(-5)) (b:=(0)) eq; omega
    have h7_0_p : atom J 7 ≠ atom J 0 := fun eq => dis (6) (-4) eq.symm
    have h7_4_p : atom J 7 ≠ atom J 4 := by intro eq; have h := time (v:=1) (a:=(-4)) (b:=(0)) eq; omega
    have h7_6_p : atom J 7 ≠ atom J 6 := by intro eq; have h := time (v:=1) (a:=(-4)) (b:=(-5)) eq; omega
    have h8_0_p : atom J 8 ≠ atom J 0 := by
      intro eq
      have h : point J 2 (-7) = point J 1 (4) := arr (u:=8) (v:=0) eq
      rw [cP] at h
      change point J 0 (-4) = point J 1 (4) at h
      exact dis _ _ h
    have h8_4_p : atom J 8 ≠ atom J 4 := by
      intro eq
      have h : point J 2 (-7) = point J 2 (0) := arr (u:=8) (v:=4) eq
      rw [cP,cP] at h
      change point J 0 (-4) = point J 0 (3) at h
      have hh := time h
      omega
    have h8_6_p : atom J 8 ≠ atom J 6 := by
      intro eq
      have h : point J 2 (-7) = point J 3 (-5) := arr (u:=8) (v:=6) eq
      rw [cP,dP] at h
      change point J 0 (-4) = point J 1 (-5) at h
      exact dis _ _ h
    have h9_0_p : atom J 9 ≠ atom J 0 := fun eq => dis (6) (-9) eq.symm
    have h9_4_p : atom J 9 ≠ atom J 4 := by intro eq; have h := time (v:=1) (a:=(-9)) (b:=(0)) eq; omega
    have h9_6_p : atom J 9 ≠ atom J 6 := by intro eq; have h := time (v:=1) (a:=(-9)) (b:=(-5)) eq; omega
    have h10_0_p : atom J 10 ≠ atom J 0 := by intro eq; have h := time (v:=0) (a:=(0)) (b:=(6)) eq; omega
    have h10_4_p : atom J 10 ≠ atom J 4 := fun eq => dis (0) (0) eq
    have h10_6_p : atom J 10 ≠ atom J 6 := fun eq => dis (0) (-5) eq
    fin_cases i
    · simp [weight,value]
    · simp [weight,value,h1_0_p,h1_4_p,h1_6_p]
    · simp [weight,value,h2_0_p,h2_4_p,h2_6_p]
    · simp [weight,value,h3_0_p,h3_4_p,h3_6_p]
    · simp [weight,value,h4_0_p]
    · have e : atom J 5 = atom J 1 := d
      change weight J true (atom J 5) = value true 5
      rw [e]
      simp [weight,value,h1_0_p,h1_4_p,h1_6_p]
    · simp [weight,value,h6_0_p,h6_4_p]
    · simp [weight,value,h7_0_p,h7_4_p,h7_6_p]
    · simp [weight,value,h8_0_p,h8_4_p,h8_6_p]
    · simp [weight,value,h9_0_p,h9_4_p,h9_6_p]
    · simp [weight,value,h10_0_p,h10_4_p,h10_6_p]

end
open Lean in
run_cmd do
  let as ← Lean.collectAxioms ``exact_values
  unless as.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {as}"
end AK3.RestartLastTwo.Weights
