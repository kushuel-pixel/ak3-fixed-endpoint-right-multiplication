import AK3EAxisBackslide

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup (mk invRev)
open AK3.EUniqueBridge (walk_same_end_iff)
open AK3.ESymbolic.Long (V)

theorem exact_max_backward {f z} (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (A B : CyclicRead (Long.graph (Mixed.tape_legal hs hl hr)))
    (distinct : A.vertex≠B.vertex) (sameHead : A.word.head?=B.word.head?) :
    ∃ (A' B' : CyclicRead (Long.graph (Mixed.tape_legal hs hl hr))) (common : Word),
      A.value=conjugate (mk common) A'.value ∧ B.value=conjugate (mk common) B'.value ∧
      SameVisits A A' ∧ SameVisits B B' ∧ A'.vertex≠B'.vertex ∧
      A'.word.head?=B'.word.head? ∧ A'.word.getLast?≠B'.word.getLast? := by
  let G := Long.graph (Mixed.tape_legal hs hl hr)
  generalize E : Theta.commonSplit (invRev A.word) (invRev B.word) = pair
  rcases pair with ⟨p,a,b⟩
  have h := Theta.commonSplit_exact (invRev A.word) (invRev B.word)
  rw [E] at h
  obtain ⟨la,lb,choice⟩ := h
  have Ar := walk_inv G A.path
  have Br := walk_inv G B.path
  obtain ⟨u,Pa,_⟩ := walk_split G (la ▸ Ar)
  obtain ⟨v,Pb,_⟩ := walk_split G (lb ▸ Br)
  have an := Theta.residual_ne hs hm hl hr Ar (cyclic_inverse A.reduced)
    (Theta.nonempty_inv A.nonempty) distinct Pa Pb la
  have bn := Theta.residual_ne hs hm hl hr Br (cyclic_inverse B.reduced)
    (Theta.nonempty_inv B.nonempty) (Ne.symm distinct) Pb Pa lb
  have neq := (choice.resolve_left an).resolve_left bn
  obtain ⟨U,uw,Up,uc,uv⟩ := back_rebase A la
  obtain ⟨W,ww,Wp,wc,wv⟩ := back_rebase B lb
  have different : U.vertex≠W.vertex := fun e=>distinct ((walk_same_end_iff G Up Wp).mpr e)
  have hFirst : U.word.head?=W.word.head? := by
    by_cases ep : p=[]
    · subst p
      have aw := congrArg invRev la
      have bw := congrArg invRev lb
      simp only [List.nil_append,FreeGroup.invRev_invRev] at aw bw
      simpa [uw,ww,←aw,←bw] using sameHead
    · have ne : invRev p≠[] := Theta.nonempty_inv ep
      cases R : invRev p with
      | nil => exact False.elim (ne R)
      | cons a rem => simp [uw,ww,R]
  have hLast : U.word.getLast?≠W.word.getLast? := by
    intro same
    rw [uw,ww,Theta.rest_last (Theta.nonempty_inv an),Theta.rest_last (Theta.nonempty_inv bn),
      Theta.reverse_last,Theta.reverse_last] at same
    exact neq (Theta.flip_option_injective same)
  exact ⟨U,W,p,uc,wc,uv,wv,different,hFirst,hLast⟩

open Lean in
run_cmd do
  for d in [``exact_max_backward] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
