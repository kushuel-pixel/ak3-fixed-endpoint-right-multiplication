import AK3EThetaMixedEnvelope

namespace AK3.ESymbolic.Theta
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESymbolic.Long (NoBack)
open FreeGroup (invRev IsCyclicallyReduced)

theorem reverse_head (w : Word) : (invRev w).head?=w.getLast?.map flip := by
  change ((w.map AK3.Terminal.SPSM.E3Graph.flip).reverse).head?=_
  simp only [List.head?_reverse,List.getLast?_map]

theorem reverse_last (w : Word) : (invRev w).getLast?=w.head?.map flip := by
  change ((w.map AK3.Terminal.SPSM.E3Graph.flip).reverse).getLast?=_
  simp only [List.getLast?_reverse,List.head?_map]

theorem flip_option_injective {a b : Option Letter} (P : a.map flip=b.map flip) : a=b := by
  cases a <;> cases b
  · rfl
  · cases P
  · cases P
  · apply congrArg some
    have e := congrArg AK3.Terminal.SPSM.E3Graph.flip (Option.some.inj P)
    simpa only [AK3.Terminal.SPSM.E3Graph.flip_flip] using e

theorem seams_of_cyclic {p a : Word} (np : p≠[]) (na : a≠[])
    (R : IsCyclicallyReduced (p++a)) :
    p.head?≠a.getLast?.map flip ∧ p.getLast?≠a.head?.map flip := by
  have someHead : ∀ w : Word, w≠[] → ∃ x, w.head?=some x := by
    intro w nz
    cases w with
    | nil => exact False.elim (nz rfl)
    | cons x w => exact ⟨x,rfl⟩
  obtain ⟨pa,hp⟩ := someHead p np
  obtain ⟨aa,ha⟩ := someHead a na
  let pl := p.getLast np
  let al := a.getLast na
  have lp : p.getLast?=some pl := List.getLast?_eq_some_getLast np
  have la : a.getLast?=some al := List.getLast?_eq_some_getLast na
  have hp' : pa∈(p++a).head? := by simp [hp]
  have la' : al∈(p++a).getLast? := by simp [la]
  have Pn := Overlap.good_letters_no_cancel (R.2 al la' pa hp')
  have Pre := Overlap.noBack_of_reduced R.1
  have Qn := (List.isChain_append.mp Pre).2.2 pl (by simp [lp]) aa (by simp [ha])
  constructor
  · intro z
    exact Pn (Option.some.inj (by simpa [hp,la] using z))
  · intro z
    apply Qn
    have H : pl=flip aa := Option.some.inj (by simpa [lp,ha] using z)
    have e := congrArg AK3.Terminal.SPSM.E3Graph.flip H
    simpa only [AK3.Terminal.SPSM.E3Graph.flip_flip] using e.symm

theorem three_distinct {f : Fin 3→Option Letter}
    (a : f 0≠f 1) (b : f 0≠f 2) (c : f 1≠f 2) :
    ∀ i j, f i=f j → i=j := by
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (a e)
  · exact False.elim (b e)
  · exact False.elim (a e.symm)
  · rfl
  · exact False.elim (c e)
  · exact False.elim (b e.symm)
  · exact False.elim (c e.symm)
  · rfl

theorem nonempty_inv {a : Word} (h : a≠[]) : invRev a≠[] := by
  intro e
  apply h
  simpa using congrArg invRev e

/-- For a nonempty common arc, both arms need only the two maximality
seams (different first and last letters of the residual words). The
other four endpoint separations follow from reduction of the two rows. -/
theorem admissible_of_maximal_seams {p a b : Word}
    (np : p≠[]) (na : a≠[]) (nb : b≠[])
    (RA : IsCyclicallyReduced (p++a)) (RB : IsCyclicallyReduced (p++b))
    (left : a.getLast?≠b.getLast?) (right : a.head?≠b.head?) :
    Admissible (selected p a b) := by
  have sa := seams_of_cyclic np na RA
  have sb := seams_of_cyclic np nb RB
  have A := List.isChain_append.mp (Overlap.noBack_of_reduced RA.1)
  have B := List.isChain_append.mp (Overlap.noBack_of_reduced RB.1)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · simpa [selected] using np
    · simpa [selected] using nonempty_inv na
    · simpa [selected] using nonempty_inv nb
  · intro i
    fin_cases i
    · simpa [selected] using A.1
    · simpa [selected] using Switch.noBack_inverse A.2.1
    · simpa [selected] using Switch.noBack_inverse B.2.1
  · intro i j H
    have go : ∀ (i j : Fin 3), (selected p a b i).head?=(selected p a b j).head? → i=j :=
      three_distinct (f:=fun j => (selected p a b j).head?)
        (by simpa [selected,reverse_head] using sa.1)
        (by simpa [selected,reverse_head] using sb.1)
        (by
          intro Eq
          apply left
          apply flip_option_injective
          simpa [selected,reverse_head] using Eq)
    exact go i j (by simpa only [List.head?_eq_getElem?] using H)
  · intro i j H
    have go : ∀ (i j : Fin 3), (selected p a b i).getLast?=(selected p a b j).getLast? → i=j :=
      three_distinct (f:=fun j => (selected p a b j).getLast?)
        (by simpa [selected,reverse_last] using sa.2)
        (by simpa [selected,reverse_last] using sb.2)
        (by
          intro Eq
          apply right
          apply flip_option_injective
          simpa [selected,reverse_last] using Eq)
    exact go i j (by simpa only [List.getLast?_eq_getElem?] using H)

open Lean in
run_cmd do
  for d in [``reverse_head,``reverse_last,``seams_of_cyclic,``admissible_of_maximal_seams] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Theta
