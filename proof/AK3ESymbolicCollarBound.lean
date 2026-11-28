import AK3ESymbolicShortAll

namespace AK3.ESymbolic.Short
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge.Fixture (x X y Y)

def alphabet (f : Family) : List Letter :=
  if f=0 then [x,y] else if f=1 then [X,Y] else [x,Y]

def orientedAlphabet (f : Family) (backward : Bool) : List Letter :=
  if backward then (alphabet f).map AK3.Terminal.SPSM.E3Graph.flip else alphabet f

theorem petal_period_length_bound : ∀ i sg, (period i sg).length≤13 := by decide +kernel

theorem petal_period_all_letters : ∀ i sg (a : Letter), a ∈ period i sg := by decide +kernel

theorem width_eight_check : ∀ f i sg (j : Fin 14) (backward : Bool),
    j.val+8≤(period i sg).length →
    (((period i sg).drop j.val).take 8).all
      (fun a => decide (a ∈ orientedAlphabet f backward))=false := by decide +kernel

theorem oriented_period_factor_length_le_seven (f : Family) (i : PetalStart) (sg backward : Bool)
    (p b q : Word) (he : period i sg=p++b++q)
    (h : ∀ a∈b, a ∈ orientedAlphabet f backward) : b.length≤7 := by
  by_contra hh
  have hb : 8≤b.length := by omega
  have hh' : p.length+8≤(period i sg).length := by
    rw [he,List.length_append,List.length_append]
    omega
  have hbnd := petal_period_length_bound i sg
  let j : Fin 14 := ⟨p.length,by omega⟩
  have no := width_eight_check f i sg j backward hh'
  have eq : (((period i sg).drop j.val).take 8)=b.take 8 := by
    change (((period i sg).drop p.length).take 8)=_
    rw [he,List.append_assoc,List.drop_left,List.take_append_of_le_length hb]
  rw [eq] at no
  have yes : (b.take 8).all (fun a => decide (a ∈ orientedAlphabet f backward))=true :=
    List.all_eq_true.mpr (fun a ha => decide_eq_true (h a (List.mem_of_mem_take ha)))
  rw [yes] at no
  cases no

open Lean in
run_cmd do
  for d in [``petal_period_length_bound,``petal_period_all_letters,``width_eight_check,
      ``oriented_period_factor_length_le_seven] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Short
