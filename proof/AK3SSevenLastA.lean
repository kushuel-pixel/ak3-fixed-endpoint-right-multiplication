import AK3SSevenLastRepr
import AK3SSevenFastParts

namespace AK3.SSeven
open Verify.AtomicSemantics Verify.ReducedWords
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
private theorem append_eq {a b c d : Word} (A : a=b) (C : c=d) : a++c=b++d :=
  congrArg₂ List.append A C
private theorem inv_append_eq {a b c d : Word} (A : FreeGroup.invRev a=b) (C : FreeGroup.invRev c=d) :
    FreeGroup.invRev (a++c)=d++b := by rw [FreeGroup.invRev_append,A,C]
private theorem la0 : partA0=lastA0 := rfl
private theorem la1 : partA1=lastA1 := rfl
private theorem la2 : partA2=lastA2 := rfl
private theorem la3 : partA3=lastA3 := rfl
private theorem la4 : partA4=lastA4 := rfl
private theorem la5 : partA5=lastA5 := rfl
private theorem la6 : partA6=lastA6 := rfl
private theorem la7 : partA7=lastA7 := rfl
theorem last_aWord : aWord=lastATape := by
  have J : aWord=(partA0++(partA1++(partA2++(partA3++(partA4++(partA5++(partA6++partA7))))))) := by simpa only [List.append_assoc] using A_base_pieces
  exact J.trans (append_eq la0 (append_eq la1 (append_eq la2 (append_eq la3 (append_eq la4 (append_eq la5 (append_eq la6 (la7))))))))

open Lean in
run_cmd do
  for n in [``last_aWord] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
