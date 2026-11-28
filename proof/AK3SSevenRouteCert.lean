import AK3SSevenBoundaries

namespace AK3.SSeven
open Verify.AtomicSemantics
open FreeGroup (mk reduce invRev IsReduced)

theorem seamCertificate {a b l c r w : Word}
    (A : a=l++c) (B : b=invRev c++r) (O : w=l++r) (R : IsReduced w) :
    reduce (a++b)=w := by
  have E : mk (a++b)=mk w := by
    rw [A,B,O]
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group
  calc
    reduce (a++b) = (mk (a++b)).toWord := FreeGroup.toWord_mk.symm
    _ = (mk w).toWord := congrArg FreeGroup.toWord E
    _ = w := by rw [FreeGroup.toWord_mk,R.reduce_eq]

theorem conjugationCertificate {a : Letter} {v t w : Word}
    (A : reduce ([a]++v)=t) (B : reduce (t++invRev [a])=w) :
    wordConj a v=w := by
  unfold wordConj
  rw [←FreeGroup.reduce_append_reduce_reduce,
    show reduce (invRev [a])=invRev [a] from by
      rfl,A,B]

open Lean in
run_cmd do
  for n in [``seamCertificate,``conjugationCertificate] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
