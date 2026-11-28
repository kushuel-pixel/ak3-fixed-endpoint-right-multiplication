import AK3SSevenData

namespace AK3.SSeven
open Verify.AtomicSemantics

/-- Reversed stack, so chronological reading is a composable left fold. -/
def fastStep (s : Sheet×Tape) (a : Letter) : Sheet×Tape :=
  let q := letterStep s.1 a
  (q.1,q.2.foldl (fun w t=>normStep t w) s.2)

def fastRun (w : Word) (s : Sheet×Tape) : Sheet×Tape := w.foldl fastStep s

def fastRead (w : Word) (i : Sheet) : Sheet×Tape :=
  let t := fastRun w (i,[])
  (t.1,t.2.reverse)

theorem fast_append (w z : Word) (s : Sheet×Tape) :
    fastRun (w++z) s=fastRun z (fastRun w s) := by simp [fastRun,List.foldl_append]

theorem eval_op {G : Type} [Group G] (y u : G) (w : Tape) :
    MulOpposite.unop (evaluate (MulOpposite.op y) (MulOpposite.op u) w) =
        evaluate y u w.reverse := by
  induction w with
  | nil => simp [evaluate]
  | cons a w ih =>
    rw [List.reverse_cons,evaluate_append]
    simp only [evaluate,MulOpposite.unop_mul,ih,mul_one]
    unfold sylEval
    by_cases A : a.1=0 <;> simp [A,MulOpposite.unop_pow]

theorem fastPush_eval {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1)
    (a : Syll) (w : Tape) :
    evaluate y u (normStep a w).reverse =
      evaluate y u w.reverse * sylEval y u a := by
  have Y' : (MulOpposite.op y)^5=1 := by simpa using congrArg MulOpposite.op Y
  have U' : (MulOpposite.op u)^5=1 := by simpa using congrArg MulOpposite.op U
  have H := congrArg MulOpposite.unop
    (normStep_sound (MulOpposite.op y) (MulOpposite.op u) Y' U' a w)
  simp only [MulOpposite.unop_mul,eval_op] at H
  simpa [sylEval,MulOpposite.unop_pow,apply_ite] using H

theorem fastAdd_eval {G : Type} [Group G] (y u : G) (Y : y^5=1) (U : u^5=1)
    (a w : Tape) :
    evaluate y u (a.foldl (fun w t=>normStep t w) w).reverse =
      evaluate y u w.reverse * evaluate y u a := by
  induction a generalizing w with
  | nil => simp [evaluate]
  | cons s a ih => simp only [List.foldl_cons,ih,fastPush_eval y u Y U,evaluate,mul_assoc]

open Lean in
run_cmd do
  for n in [``fast_append,``eval_op,``fastPush_eval,``fastAdd_eval] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
