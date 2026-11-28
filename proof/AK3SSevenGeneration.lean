import AK3SSevenAction

namespace AK3.SSeven

variable {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1)

include Y U in
theorem inv_eval (w : Tape) :
    evaluate y u (inverseTape w)=(evaluate y u w)⁻¹ := by
  induction w with
  | nil => simp [inverseTape,evaluate]
  | cons a w ih =>
    unfold inverseTape at *
    rw [List.reverse_cons,List.map_append,evaluate_append,ih]
    simp [evaluate,backward_token y u Y U,mul_inv_rev]

include Y U in
theorem shift_eval (k : Nat) (w : Tape) :
    evaluate y u (yshift k w)=(y^k)⁻¹ * evaluate y u w * y^k := by
  have A := backward_token y u Y U (0,k)
  change sylEval y u (0,5-k%5)=(y^k)⁻¹ at A
  rw [yshift,show ((0,5-k%5)::w++[(0,k)])=[(0,5-k%5)]++w++[(0,k)] by rfl,
    evaluate_append,evaluate_append,evaluate,evaluate,evaluate,evaluate,
    mul_one,mul_one,A]
  all_goals rfl

include Y U in
theorem based_dies (R : ∀ i, evaluate y u (relator i)=1) (i : Sheet) :
    evaluate y u (basedRow i)=1 := by
  have h := R i
  rw [←relator_rotations,normal_sound y u Y U] at h
  change evaluate y u ((basedRow i).drop (rotationAt i) ++ (basedRow i).take (rotationAt i))=1 at h
  rw [evaluate_append] at h
  conv_lhs => rw [←List.take_append_drop (rotationAt i) (basedRow i),evaluate_append]
  have E := congrArg (fun x : G => (evaluate y u ((basedRow i).drop (rotationAt i)))⁻¹*x) h
  simp [←mul_assoc] at E
  rw [E,inv_mul_cancel]

theorem fifth_inv_eq_square_cube (g : G) (H : g^5=1) : (g^2)⁻¹=g^3 := by
  apply mul_left_cancel (a:=g^2)
  rw [mul_inv_cancel,←pow_add]
  exact H.symm

theorem fifth_inv_eq_four (g : G) (H : g^5=1) : g⁻¹=g^4 := by
  apply mul_left_cancel (a:=g)
  rw [mul_inv_cancel,←pow_succ']
  exact H.symm

def powerTotal (a : Tape) : Nat :=
  (a.map (fun s => (if s.1=0 then 1 else 3)*s.2)).sum

theorem eval_powers (t : Tape) : evaluate y (y^3) t=y^powerTotal t := by
  induction t with
  | nil => simp [evaluate,powerTotal]
  | cons a t ih =>
    simp only [evaluate,ih,powerTotal,List.map_cons,List.sum_cons]
    by_cases H : a.1=0
    · simp [sylEval,H,pow_add]
    · simp [sylEval,H,pow_add,←pow_mul]

include Y in
theorem p_eval_pow : evaluate y (y^3) pTape=y^2 := by
  rw [eval_powers]
  change y^72=y^2
  exact (fifth_mod y Y 72).symm

theorem fifth_inv_cube_eq_sq (g : G) (H : g^5=1) : (g^3)⁻¹=g^2 := by
  apply mul_left_cancel (a:=g^3)
  rw [mul_inv_cancel,←pow_add]
  exact H.symm

include Y U in
theorem astar_eval_word : evaluate y u astarAtZero=y⁻¹*(evaluate y u pTape)⁻¹ := by
  rw [←short_astar,normal_sound y u Y U,evaluate,inv_eval y u Y U]
  unfold sylEval
  simp [←fifth_inv_eq_four y Y]

include Y U in
theorem factorization_eval :
    evaluate y u (basedRow 6)= evaluate y u pTape *
      ((y^3)⁻¹*evaluate y u hTape*y^3) *
      ((y^4)⁻¹*(evaluate y u pTape)⁻¹*y^4) *
      (y⁻¹*evaluate y u pTape*y) := by
  rw [←r6_factorization,normal_sound y u Y U]
  simp only [r6Product,evaluate_append,shift_eval y u Y U, inv_eval y u Y U,pow_one,mul_assoc]

include Y U in
theorem r6_prevents_trivial_astar (R : evaluate y u (basedRow 6)=1) (YN : y≠1) :
    evaluate y u astarAtZero≠1 := by
  intro E
  have H := astar_eval_word y u Y U
  rw [E] at H
  have P : evaluate y u pTape=y⁻¹ := by
    have a := congrArg (fun g : G=>g * evaluate y u pTape) H
    simpa [mul_assoc] using a
  have F := factorization_eval y u Y U
  rw [R,P,inv_inv] at F
  have T : y⁻¹ * ((y^3)⁻¹ * evaluate y u hTape * y^3) *
      ((y^4)⁻¹ * y * y^4) * (y⁻¹*y⁻¹*y) =
      (y^4)⁻¹*evaluate y u hTape*y^3 := by group
  rw [T] at F
  have H' := congrArg (fun g : G=>y^4*g*(y^3)⁻¹) F
  have hy : evaluate y u hTape = y := by
    calc
      evaluate y u hTape = y^4*((y^4)⁻¹*evaluate y u hTape*y^3)*(y^3)⁻¹ := by group
      _ = y^4*1*(y^3)⁻¹ := H'.symm
      _ = y := by group
  have hy' : y*u^4*y^3=y := by
    have E0 : evaluate y u hTape=y*u^4*y^3 := by simp [hTape,evaluate,sylEval,mul_assoc]
    rwa [←E0]
  have Eu := congrArg (fun g : G=>y⁻¹*g*(y^3)⁻¹) hy'
  have eu : u^4=y^2 := by
    calc
      u^4 = y⁻¹*(y*u^4*y^3)*(y^3)⁻¹ := by group
      _ = y⁻¹*y*(y^3)⁻¹ := Eu
      _ = y^2 := by rw [inv_mul_cancel,one_mul,fifth_inv_cube_eq_sq y Y]
  have UY : u=y^3 := by
    have K := congrArg Inv.inv ((fifth_inv_eq_four u U).trans eu)
    rw [inv_inv,fifth_inv_eq_square_cube _ Y] at K
    exact K
  have P' := P
  rw [UY,p_eval_pow y Y] at P'
  have Q : y^3=1 := by rw [pow_succ,P',inv_mul_cancel]
  have Q2 : y^2=1 := by
    have Z : y^(3+2)=1 := Y
    rwa [pow_add,Q,one_mul] at Z
  apply YN
  have L : y^3=y^2*y := pow_succ _ _
  rwa [Q,Q2,one_mul,eq_comm] at L

open Lean in
run_cmd do
  for n in [``based_dies,``inv_eval,``shift_eval,``p_eval_pow,``astar_eval_word,``factorization_eval,``r6_prevents_trivial_astar] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
