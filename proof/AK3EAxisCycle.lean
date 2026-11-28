import AK3EThetaLeftAligned

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops (Signed NoSignedLoops)
open FreeGroup (IsCyclicallyReduced)
open AK3.ESymbolic.Theta (Signs arm_levels opposite)
open AK3.ESymbolic.Long (NoBack)

def position (w : Word) (i : Nat) : Nat := if i=w.length then 0 else i

inductive Step (w : Word) : Nat → Letter → Nat → Prop
  | forward (i : Nat) (hi : i < w.length) : Step w (position w i) w[i] (position w (i+1))
  | backward (i : Nat) (hi : i < w.length) : Step w (position w (i+1)) (flip w[i]) (position w i)

theorem source_fwd {w i} (hi : i < List.length w) : position w i=i :=
  by simp [position,show i≠w.length by omega]

theorem source_bwd_inj {w i j} (_hi : i < List.length w) (_hj : j < w.length)
    (E : position w (i+1)=position w (j+1)) : i=j := by
  by_cases il : i+1=w.length <;> by_cases jl : j+1=w.length <;> simp [position,il,jl] at E
  all_goals omega

theorem step_cases {w u a v} (h : Step w u a v) :
    (∃ i, ∃ hi : i < w.length, u=position w i ∧ v=position w (i+1) ∧ a=w[i]) ∨
    (∃ i, ∃ hi : i < w.length, u=position w (i+1) ∧ v=position w i ∧ a=flip w[i]) := by
  cases h with
  | forward i hi => exact Or.inl ⟨i,hi,rfl,rfl,rfl⟩
  | backward i hi => exact Or.inr ⟨i,hi,rfl,rfl,rfl⟩

theorem step_inverse {w u a v} (h : Step w u a v) : Step w v (flip a) u := by
  cases h with
  | forward i hi => exact .backward i hi
  | backward i hi => simpa using Step.forward i hi

theorem same_source_diff_direction {w i j} (R : IsCyclicallyReduced w)
    (hi : i < w.length) (hj : j < w.length)
    (H : position w i=position w (j+1)) : w[i] ≠ flip w[j] := by
  rw [source_fwd hi] at H
  by_cases end' : j+1=w.length
  · have zj : w.length-1=j := by omega
    have i0 : i=0 := by simpa [position,end'] using H
    have head : w.head?=some w[i] := by
      rw [List.head?_eq_getElem?,←i0,List.getElem?_eq_getElem hi]
    have tail : w.getLast?=some w[j] := by
      rw [List.getLast?_eq_getElem?,zj,List.getElem?_eq_getElem hj]
    exact Overlap.good_letters_no_cancel (R.2 _ (by simp [tail]) _ (by simp [head]))
  · have i0 : i=j+1 := by simpa [position,end'] using H
    clear H
    subst i
    exact List.isChain_iff_getElem.mp (Overlap.noBack_of_reduced R.1) j hi

theorem step_functional {w u a v t} (R : IsCyclicallyReduced w) (H : Step w u a v)
    (K : Step w u a t) : v=t := by
  rcases step_cases H with ⟨i,hi,rfl,rfl,rfl⟩ | ⟨i,hi,rfl,rfl,rfl⟩
  · rcases step_cases K with ⟨j,hj,E,rfl,_⟩ | ⟨j,hj,E,rfl,lab⟩
    · rw [source_fwd hi,source_fwd hj] at E
      cases E
      rfl
    · exact False.elim (same_source_diff_direction R hi hj E lab)
  · rcases step_cases K with ⟨j,hj,E,rfl,lab⟩ | ⟨j,hj,E,rfl,_⟩
    · exact False.elim (same_source_diff_direction R hj hi E.symm lab.symm)
    · have eq := source_bwd_inj hi hj E
      cases eq
      rfl

open Classical in
noncomputable def pick (w : Word) (u : Nat) (a : Letter) : Option Nat :=
  if h : ∃ v, Step w u a v then some (Classical.choose h) else none

theorem picked_iff {w u a v} (R : IsCyclicallyReduced w) :
    pick w u a=some v ↔ Step w u a v := by
  classical
  unfold pick
  split
  · rename_i h
    constructor
    · intro y; cases y; exact Classical.choose_spec h
    · intro y; exact congrArg some (step_functional R (Classical.choose_spec h) y)
  · rename_i H
    simp only [reduceCtorEq,false_iff]
    exact fun e=>H ⟨v,e⟩

noncomputable def graph {w : Word} (R : IsCyclicallyReduced w) : Graph Nat where
  edge := pick w
  back h := (picked_iff R).mpr (step_inverse ((picked_iff R).mp h))

theorem reads_from {w} (R : IsCyclicallyReduced w) {i} (hi : i≤w.length) :
    (graph R).walk (position w i) (w.drop i)=some 0 := by
  by_cases h : i < w.length
  · rw [List.drop_eq_getElem_cons h]
    have E := (picked_iff R).mpr (Step.forward i h)
    change ((pick w (position w i) w[i]).bind (fun t => (graph R).walk t (w.drop (i+1))))=some 0
    rw [E]
    exact reads_from R (by omega)
  · have e : i=w.length := by omega
    subst i
    simp [position,Graph.walk]
termination_by w.length-i
decreasing_by omega

theorem head_read {w} (R : IsCyclicallyReduced w) : (graph R).walk 0 w=some 0 := by
  have A := reads_from R (i:=0) (by omega)
  simpa [position] using A

theorem actual_root_germs {w} (R : IsCyclicallyReduced w) {a v}
    (E : (graph R).edge 0 a=some v) : some a=w.head? ∨ some (flip a)=w.getLast? := by
  rcases step_cases ((picked_iff R).mp E) with ⟨i,hi,X,_,rfl⟩ | ⟨i,hi,X,_,rfl⟩
  · rw [source_fwd hi] at X
    subst i
    exact Or.inl (by rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi])
  · have hi' : i+1=w.length := by
      by_contra C
      simp [position,C] at X
    have i' : w.length-1=i := by omega
    exact Or.inr (by rw [AK3.Terminal.SPSM.E3Graph.flip_flip,List.getLast?_eq_getElem?,i',List.getElem?_eq_getElem hi])

theorem noSigned_cycle {w} (R : IsCyclicallyReduced w) (U : ∀ σ, ¬Signed σ w) :
    NoSignedLoops (graph R) := by
  intro σ x r nr sr E
  obtain ⟨K,zero,tail,strict⟩ := arm_levels σ w 0
    (fun up => False.elim (U σ up)) (fun dn => False.elim (U (opposite σ) dn))
  have eq (i : Nat) : K (position w i)=K i := by
    by_cases j : i=w.length
    · simp [position,j,zero,tail]
    · simp [position,j]
  have step {a u v} (e : (graph R).edge u a=some v) (s : a.2=σ a.1) : K u<K v := by
    rcases step_cases ((picked_iff R).mp e) with ⟨i,hi,rfl,rfl,rfl⟩ | ⟨i,hi,rfl,rfl,rfl⟩ <;>
      rw [eq,eq]
    · exact (strict i hi).1 s
    · apply (strict i hi).2
      intro h
      change (!w[i].2)=σ w[i].1 at s
      rw [←h] at s
      have no : ∀ b : Bool, (!b)≠b := by decide +kernel
      exact no _ s
  have high {u v : Nat} {a : Word} (T : (graph R).walk u a=some v) (S : Signed σ a) :
      K u+(a.length:Int)≤K v := by
    induction a generalizing u with
    | nil =>
      have eq : u=v := Option.some.inj T
      subst v
      simp
    | cons a w ih =>
      obtain ⟨t,e,Q⟩ := walk_split (graph R) (show (graph R).walk u ([a]++w)=some v from T)
      have e' : (graph R).edge u a=some t := by simpa [Graph.walk] using e
      have x := step e' (S a List.mem_cons_self)
      have y := ih Q (fun b bmem=>S b (.tail _ bmem))
      simp only [List.length_cons,Nat.cast_add]
      omega
  have h := high E sr
  have hn := List.length_pos_iff.mpr nr
  omega

open Lean in
run_cmd do
  for d in [``step_functional,``picked_iff,``head_read,``actual_root_germs,``noSigned_cycle] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
