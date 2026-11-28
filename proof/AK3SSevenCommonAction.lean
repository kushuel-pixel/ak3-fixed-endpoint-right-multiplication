import AK3SSevenCommonKernel

namespace AK3.SSeven
open Verify.AtomicSemantics FreeGroup MulOpposite
set_option maxRecDepth 16000

variable {G : Type} [Group G] (y u : G)
variable (Y : y^5=1) (U : u^5=1) (R : ∀ i, evaluate y u (relator i)=1)

include Y U in
theorem f_fixed_zero : applyAction y u (mk fWord) (0,1)=(0,1) := by
  exact (apply_fast y u Y U fWord 0 1).trans (by
    rw [f_fast_zero]
    simp [evaluate])

include Y U R in
theorem A_label_ne_one (H : y≠1) : evaluate y u aAtZero≠1 := by
  have D := based_dies y u Y U R 6
  have H1 := r6_prevents_trivial_astar y u Y U D H
  rw [←fast_short_normal,normal_sound y u Y U,evaluate_append,inv_eval y u Y U,D,inv_one,one_mul] at H1
  exact H1

include Y U in
private theorem fixed_sheet {w : Word} {i : Sheet} {g : G}
    (F : applyAction y u (mk w) (i,g)=(i,g)) : (fastRead w i).1=i :=
  congrArg (fun p : Sheet×G=>p.1) ((apply_fast y u Y U w i g).symm.trans F)

include Y U in
private theorem fixed_label {w : Word} {i : Sheet} {g : G} {t : Tape}
    (T : fastRead w i=(i,t)) (H : applyAction y u (mk w) (i,g)=(i,g)) :
    evaluate y u t=1 := by
  have E := (apply_fast y u Y U w i g).symm.trans H
  rw [T] at E
  apply mul_left_cancel (a:=g)
  rw [mul_one]
  exact congrArg (fun p : Sheet×G=>p.2) E

include Y U R in
theorem A_no_fix (H : y≠1) (p : Sheet×G) : applyAction y u (mk AWord) p≠p := by
  rcases p with ⟨i,g⟩
  intro E
  have F : (fastRead AWord i).1=i := fixed_sheet y u Y U (w:=AWord) E
  have I0 : i=0 := twoFix i ((A_base i).symm.trans F)
  subst i
  exact A_label_ne_one y u Y U R H
    (fixed_label y u Y U fast_A_0 E)

theorem action_inv_cancel (c : Verify.F) (p : Sheet×G) :
    applyAction y u c⁻¹ (applyAction y u c p)=p := by
  rw [←apply_mul,mul_inv_cancel]
  simp [applyAction]

theorem inverse_action_cancel (c : Verify.F) (p : Sheet×G) :
    applyAction y u c (applyAction y u c⁻¹ p)=p := by
  rw [←apply_mul,inv_mul_cancel]
  simp [applyAction]

theorem fix_from_conj {c w : Verify.F} {p : Sheet×G}
    (H : applyAction y u (c*w*c⁻¹) p=p) :
    applyAction y u w (applyAction y u c p)=applyAction y u c p := by
  rw [apply_mul,apply_mul] at H
  have J := congrArg (applyAction y u c) H
  rwa [inverse_action_cancel] at J

theorem actual_a : mk aWord = Verify.x * mk AWord * Verify.x⁻¹ := by
  have E : mk AWord = mk (AK3.EFactor.literal "X") * mk aWord * mk (AK3.EFactor.literal "x") := by
    unfold AWord
    simp only [FreeGroup.mul_mk]
  have L : mk (AK3.EFactor.literal "X")=Verify.x⁻¹ := rfl
  have R : mk (AK3.EFactor.literal "x")=Verify.x := rfl
  rw [E,L,R]
  group

open Lean in
run_cmd do
  for n in [``f_fixed_zero,``A_label_ne_one,``A_no_fix,``fix_from_conj,``actual_a] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
