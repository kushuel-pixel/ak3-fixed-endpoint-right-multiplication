import AK3SSevenFast

namespace AK3.SSeven
open Verify.AtomicSemantics MulOpposite
open FreeGroup (mk)

theorem sheet_plus_minus (i : Sheet) : (i+1)-1=i := by fin_cases i <;> decide +kernel
theorem sheet_minus_plus (i : Sheet) : (i-1)+1=i := by fin_cases i <;> decide +kernel
theorem sheet_mulL (i : Sheet) : 2*(4*i)=i := by fin_cases i <;> decide +kernel
theorem sheet_mulR (i : Sheet) : 4*(2*i)=i := by fin_cases i <;> decide +kernel

def xAction (G : Type) : Equiv.Perm (Sheet×G) where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv p := Prod.ext (sheet_plus_minus p.1) rfl
  right_inv p := Prod.ext (sheet_minus_plus p.1) rfl

def yAction {G : Type} [Group G] (y u : G) : Equiv.Perm (Sheet×G) where
  toFun p := (4*p.1,p.2*sylEval y u (ySyll p.1))
  invFun p := (2*p.1,p.2*(sylEval y u (ySyll (2*p.1)))⁻¹)
  left_inv p := by
    dsimp only
    rw [sheet_mulL,mul_assoc,mul_inv_cancel,mul_one]
  right_inv p := by
    dsimp only
    rw [sheet_mulR,mul_assoc,inv_mul_cancel,mul_one]

def action {G : Type} [Group G] (y u : G) : Verify.F →* (Equiv.Perm (Sheet×G))ᵐᵒᵖ :=
  FreeGroup.lift (fun a=>op (if a=0 then xAction G else yAction y u))

def applyAction {G : Type} [Group G] (y u : G) (w : Verify.F) (p : Sheet×G) : Sheet×G :=
  unop (action y u w) p

theorem apply_mul {G : Type} [Group G] (y u : G) (w v : Verify.F) (p : Sheet×G) :
    applyAction y u (w*v) p=applyAction y u v (applyAction y u w p) := by
  simp only [applyAction,map_mul,unop_mul]
  rfl

theorem backward_token {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1) (a : Syll) :
    sylEval y u (inverseSyll a)=(sylEval y u a)⁻¹ := by
  let g := if a.1=0 then y else u
  change g^(5-a.2%5)=(g^a.2)⁻¹
  apply mul_left_cancel (a:=g^a.2)
  rw [mul_inv_cancel,←fifth_mod g (scalar_five y u Y U a.1) a.2,←pow_add]
  rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (by decide)))]
  exact scalar_five y u Y U a.1

theorem oneStep {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1)
    (i : Sheet) (t : G) (a : Letter) :
    applyAction y u (mk [a]) (i,t)=
      ((letterStep i a).1,t*evaluate y u (letterStep i a).2) := by
  rcases a with ⟨k,b⟩
  fin_cases k <;> cases b
  · simp [applyAction,action,FreeGroup.lift_mk,letterStep,evaluate,xAction]
  · simp [applyAction,action,FreeGroup.lift_mk,letterStep,evaluate,xAction]
  · simp [applyAction,action,FreeGroup.lift_mk,letterStep,evaluate,yAction,backward_token y u Y U]
  · simp [applyAction,action,FreeGroup.lift_mk,letterStep,evaluate,yAction]

theorem apply_fastRun {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1)
    (w : Word) (s : Sheet×Tape) (g : G) :
    applyAction y u (mk w) (s.1,g*evaluate y u s.2.reverse) =
      ((fastRun w s).1,g*evaluate y u (fastRun w s).2.reverse) := by
  induction w generalizing s with
  | nil =>
    change applyAction y u 1 (s.1,g*evaluate y u s.2.reverse) = _
    simp [applyAction,fastRun]
  | cons a w ih =>
    have e : mk (a::w)=mk [a]*mk w := by rw [FreeGroup.mul_mk];rfl
    rw [e,apply_mul,oneStep y u Y U]
    change _ = ((fastRun w (fastStep s a)).1,
      g*evaluate y u (fastRun w (fastStep s a)).2.reverse)
    have J : (letterStep s.1 a).1=(fastStep s a).1 := rfl
    rw [J]
    have H : g*evaluate y u s.2.reverse*evaluate y u (letterStep s.1 a).2 =
        g*evaluate y u (fastStep s a).2.reverse := by
      rw [mul_assoc]
      exact congrArg (fun h=>g*h) (fastAdd_eval y u Y U _ _).symm
    rw [H,ih]

theorem apply_fast {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1)
    (w : Word) (i : Sheet) (g : G) :
    applyAction y u (mk w) (i,g)=
      ((fastRead w i).1,g*evaluate y u (fastRead w i).2) := by
  simpa only [fastRead,List.reverse_nil,evaluate,mul_one] using apply_fastRun y u Y U w (i,[]) g

open Lean in
run_cmd do
  for n in [``action,``apply_mul,``backward_token,``oneStep,``apply_fastRun,``apply_fast] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
