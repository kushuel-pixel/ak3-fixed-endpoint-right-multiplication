import AK3SSevenFastParts
namespace AK3.SSeven
open Verify.AtomicSemantics
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

def baseRun (w : Word) (i : Sheet) : Sheet := w.foldl (fun j a=>(letterStep j a).1) i

theorem base_append (w z : Word) (i : Sheet) :
    baseRun (w++z) i=baseRun z (baseRun w i) := by simp [baseRun,List.foldl_append]

theorem fast_fst (w : Word) (p : Sheet×Tape) : (fastRun w p).1=baseRun w p.1 := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change (fastRun w (fastStep p a)).1=baseRun w (letterStep p.1 a).1
    rw [ih]
    rfl

theorem fast_read_fst (w : Word) (i : Sheet) : (fastRead w i).1=baseRun w i := fast_fst w (i,[])

theorem r_fast (i : Sheet) : fastRead rWord i=(i,[]) := by fin_cases i <;> decide +kernel
theorem f_fast_zero : fastRead fWord 0=(0,[]) := by decide +kernel
theorem fast_short_normal : normal (inverseTape (basedRow 6) ++ aAtZero)=astarAtZero := by decide +kernel
theorem base_partAStart (i : Sheet) : baseRun partAStart i=1*i+6 := by fin_cases i <;> decide +kernel
theorem base_partA0 (i : Sheet) : baseRun partA0 i=1*i+0 := by fin_cases i <;> decide +kernel
theorem base_partA1 (i : Sheet) : baseRun partA1 i=1*i+4 := by fin_cases i <;> decide +kernel
theorem base_partA2 (i : Sheet) : baseRun partA2 i=1*i+5 := by fin_cases i <;> decide +kernel
theorem base_partA3 (i : Sheet) : baseRun partA3 i=4*i+3 := by fin_cases i <;> decide +kernel
theorem base_partA4 (i : Sheet) : baseRun partA4 i=2*i+5 := by fin_cases i <;> decide +kernel
theorem base_partA5 (i : Sheet) : baseRun partA5 i=2*i+2 := by fin_cases i <;> decide +kernel
theorem base_partA6 (i : Sheet) : baseRun partA6 i=1*i+3 := by fin_cases i <;> decide +kernel
theorem base_partA7 (i : Sheet) : baseRun partA7 i=1*i+5 := by fin_cases i <;> decide +kernel
theorem base_partAEnd (i : Sheet) : baseRun partAEnd i=1*i+1 := by fin_cases i <;> decide +kernel
theorem A_base (i : Sheet) : (fastRead AWord i).1=2*i := by
  rw [fast_read_fst,A_pieces]
  simp only [base_append,base_partAStart,base_partA0,base_partA1,base_partA2,base_partA3,base_partA4,base_partA5,base_partA6,base_partA7,base_partAEnd]
  fin_cases i <;> decide +kernel

theorem twoFix (i : Sheet) : 2*i=i → i=0 := by fin_cases i <;> decide +kernel

open Lean in
run_cmd do
  for n in [``fast_fst,``A_base,``r_fast,``f_fast_zero,``fast_short_normal,``twoFix] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
