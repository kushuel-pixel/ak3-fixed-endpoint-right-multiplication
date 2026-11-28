import AK3SSevenLastA

namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
private theorem inv_append_eq {a b c d : Word}
    (A : FreeGroup.invRev a=b) (C : FreeGroup.invRev c=d) :
    FreeGroup.invRev (a++c)=d++b := by rw [FreeGroup.invRev_append,A,C]
private theorem lb0 : FreeGroup.invRev partb0=lastB0 := rfl
private theorem lb1 : FreeGroup.invRev partb1=lastB1 := rfl
private theorem lb2 : FreeGroup.invRev partb2=lastB2 := rfl
private theorem lb3 : FreeGroup.invRev partb3=lastB3 := rfl
private theorem lb4 : FreeGroup.invRev partb4=lastB4 := rfl
private theorem lb5 : FreeGroup.invRev partb5=lastB5 := rfl
private theorem lb6 : FreeGroup.invRev partb6=lastB6 := rfl
private theorem lb7 : FreeGroup.invRev partb7=lastB7 := rfl
private theorem lb8 : FreeGroup.invRev partb8=lastB8 := rfl
private theorem lb9 : FreeGroup.invRev partb9=lastB9 := rfl
private theorem lb10 : FreeGroup.invRev partb10=lastB10 := rfl
private theorem lb11 : FreeGroup.invRev partb11=lastB11 := rfl
theorem last_bWord : FreeGroup.invRev bWord=lastBTape :=
  (congrArg FreeGroup.invRev b_pieces).trans (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (inv_append_eq (lb0) lb1) lb2) lb3) lb4) lb5) lb6) lb7) lb8) lb9) lb10) lb11)

open Lean in
run_cmd do
  for n in [``last_bWord] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
