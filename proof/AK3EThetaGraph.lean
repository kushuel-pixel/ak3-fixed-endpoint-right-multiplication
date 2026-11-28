import AK3EOverlapRowTerminal

namespace AK3.ESymbolic.Theta
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESymbolic.Long (NoBack)

abbrev Wires := Fin 3 → Word
abbrev Point := Bool ⊕ (Fin 3 × Nat)

def position (W : Wires) (k : Fin 3) (i : Nat) : Point :=
  if i=0 then .inl false else if i=(W k).length then .inl true else .inr (k,i)

def HeadApart (W : Wires) : Prop :=
  ∀ i j : Fin 3, (W i)[0]?=(W j)[0]? → i=j

def TailApart (W : Wires) : Prop :=
  ∀ i j : Fin 3, (W i)[(W i).length-1]?=(W j)[(W j).length-1]? → i=j

structure Admissible (W : Wires) : Prop where
  nonempty : ∀ i, W i ≠ []
  reduced : ∀ i, NoBack (W i)
  left : HeadApart W
  right : TailApart W

inductive Step (W : Wires) : Point → Letter → Point → Prop
  | forward (k : Fin 3) (i : Nat) (hi : i < (W k).length) :
      Step W (position W k i) (W k)[i] (position W k (i+1))
  | backward (k : Fin 3) (i : Nat) (hi : i < (W k).length) :
      Step W (position W k (i+1)) (flip (W k)[i]) (position W k i)

theorem forward_coord {W k i} (hi : i < (W k).length) :
    position W k i=if i=0 then .inl false else .inr (k,i) := by
  by_cases h : i=0 <;> simp [position,h,show i≠(W k).length by omega]

theorem backward_coord {W k i} :
    position W k (i+1)=if i+1=(W k).length then .inl true else .inr (k,i+1) := by
  simp [position]

theorem position_end {W k} (nz : W k≠[]) : position W k (W k).length=.inl true := by
  have p := List.length_pos_iff.mpr nz
  simp [position,show (W k).length≠0 by omega]

theorem step_cases {W u a v} (S : Step W u a v) :
    (∃ k i, ∃ h : i < (W k).length, u=position W k i ∧ v=position W k (i+1) ∧ a=(W k)[i]) ∨
    (∃ k i, ∃ h : i < (W k).length, u=position W k (i+1) ∧ v=position W k i ∧ a=flip (W k)[i]) := by
  cases S with
  | forward k i hi => exact Or.inl ⟨k,i,hi,rfl,rfl,rfl⟩
  | backward k i hi => exact Or.inr ⟨k,i,hi,rfl,rfl,rfl⟩

theorem step_inverse {W u a v} (S : Step W u a v) : Step W v (flip a) u := by
  cases S with
  | forward k i hi => exact .backward k i hi
  | backward k i hi => simpa using Step.forward k i hi

theorem adjacent_distinct {W k} (A : Admissible W) (i : Nat)
    (hi : i+1 < (W k).length) : (W k)[i+1] ≠ flip (W k)[i] :=
  List.isChain_iff_getElem.mp (A.reduced k) i hi

theorem right_determined {W k l i j} (A : Admissible W)
    (hi : i < (W k).length) (hj : j < (W l).length)
    (eu : position W k i=position W l j) (label : (W k)[i]=(W l)[j]) : (k,i)=(l,j) := by
  rw [forward_coord hi,forward_coord hj] at eu
  by_cases zi : i=0 <;> by_cases zj : j=0
  · subst i; subst j
    have e := A.left k l (by simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
      using (congrArg some label))
    cases e; rfl
  · simp [zi,zj] at eu
  · simp [zi,zj] at eu
  · simpa [zi,zj] using eu

theorem left_determined {W k l i j} (A : Admissible W)
    (hi : i < (W k).length) (hj : j < (W l).length)
    (eu : position W k (i+1)=position W l (j+1))
    (label : flip (W k)[i]=flip (W l)[j]) : (k,i)=(l,j) := by
  rw [backward_coord,backward_coord] at eu
  by_cases zi : i+1=(W k).length <;> by_cases zj : j+1=(W l).length
  · have ei : (W k).length-1=i := by omega
    have ej : (W l).length-1=j := by omega
    have el := congrArg AK3.Terminal.SPSM.E3Graph.flip label
    simp only [AK3.Terminal.SPSM.E3Graph.flip_flip] at el
    have e := A.right k l (by rw [ei,ej,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,el])
    subst l
    have h : i=j := by omega
    exact congrArg (fun v => (k,v)) h
  · simp [zi,zj] at eu
  · simp [zi,zj] at eu
  · have h : (k,i+1)=(l,j+1) := by simpa [zi,zj] using eu
    obtain ⟨rfl,H⟩ := Prod.mk.inj h
    exact congrArg (fun v => (k,v)) (by omega : i=j)

theorem no_two_directions {W k l i j} (A : Admissible W)
    (hi : i < (W k).length)
    (eu : position W k i=position W l (j+1))
    (hj : j < (W l).length) (eq : (W k)[i]=flip (W l)[j]) : False := by
  rw [forward_coord hi,backward_coord] at eu
  by_cases ei : i=0 <;> by_cases ej : j+1=(W l).length
  · simp [ei,ej] at eu
  · simp [ei,ej] at eu
  · simp [ei,ej] at eu
  · have e : (k,i)=(l,j+1) := by simpa [ei,ej] using eu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact adjacent_distinct A j hi eq

theorem step_functional {W u a v t} (A : Admissible W)
    (V : Step W u a v) (T : Step W u a t) : v=t := by
  rcases step_cases V with ⟨k,i,hi,rfl,rfl,rfl⟩ | ⟨k,i,hi,rfl,rfl,rfl⟩
  · rcases step_cases T with ⟨l,j,hj,E,rfl,B⟩ | ⟨l,j,hj,E,rfl,B⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (right_determined A hi hj E B)
      rfl
    · exact False.elim (no_two_directions A hi E hj B)
  · rcases step_cases T with ⟨l,j,hj,E,rfl,B⟩ | ⟨l,j,hj,E,rfl,B⟩
    · exact False.elim (no_two_directions A hj E.symm hi B.symm)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (left_determined A hi hj E B)
      rfl

open Classical in
noncomputable def pick (W : Wires) (u : Point) (a : Letter) : Option Point :=
  if h : ∃ v, Step W u a v then some (Classical.choose h) else none

theorem picked_iff {W u v a} (A : Admissible W) : pick W u a=some v ↔ Step W u a v := by
  classical
  unfold pick
  split
  · rename_i h
    constructor
    · intro h'; cases h'; exact Classical.choose_spec h
    · intro h'; exact congrArg some (step_functional A (Classical.choose_spec h) h')
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun e => h ⟨v,e⟩

noncomputable def graph {W} (A : Admissible W) : Graph Point where
  edge := pick W
  back h := (picked_iff A).mpr (step_inverse ((picked_iff A).mp h))

theorem arm_read_from {W} (A : Admissible W) (k : Fin 3) {i : Nat} (hi : i≤(W k).length) :
    (graph A).walk (position W k i) ((W k).drop i)=some (.inl true) := by
  by_cases lt : i < (W k).length
  · rw [List.drop_eq_getElem_cons lt]
    have e := (picked_iff A).mpr (Step.forward k i lt)
    change ((pick W (position W k i) (W k)[i]).bind
      (fun v => (graph A).walk v ((W k).drop (i+1))))=some (.inl true)
    rw [e]
    exact arm_read_from A k (by omega)
  · have e : i=(W k).length := by omega
    subst i
    rw [position_end (A.nonempty k)]
    simp [Graph.walk]
termination_by (W k).length-i
decreasing_by omega

theorem arm_read {W} (A : Admissible W) (k : Fin 3) :
    (graph A).walk (.inl false) (W k)=some (.inl true) := arm_read_from A k (i:=0) (by omega)

open Lean in
run_cmd do
  for d in [``step_functional,``picked_iff,``graph,``arm_read] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Theta
