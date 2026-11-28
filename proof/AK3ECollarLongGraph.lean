import AK3ESymbolicCollarBound

namespace AK3.ESymbolic.Long
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge.Fixture (x X y Y)

abbrev V := Sum (Fin 22) ℕ

def pos (n i : ℕ) : V :=
  if i=0 then .inl 0 else if i=n then .inl 9 else .inr i

def Legal (f : Short.Family) (n : ℕ) (L : ℕ → Letter) : Prop :=
  (∀ i<n, L i ∈ Short.alphabet f) ∧
  (f=0 → L 0=x ∧ L (n-1)=x) ∧ (f=1 → L 0=Y ∧ L (n-1)=Y)

def petal (u : Fin 22) (a : Letter) : Option (Fin 22) :=
  let t := AK3.EUniqueBridge.Fixture.raw ⟨u.val,by omega⟩ a
  t.bind (fun v => if h : v.val<22 then some ⟨v.val,h⟩ else none)

theorem petal_back : ∀ u a v, petal u a=some v → petal v (flip a)=some u := by decide +kernel

theorem attachment_labels : ∀ f (a : Letter), a∈Short.alphabet f →
    (f=0 → a=x) → (f=1 → a=Y) →
    petal 0 a=none ∧ petal 9 (flip a)=none := by decide +kernel

theorem separate_alphabet : ∀ f (a : Letter), a∈Short.alphabet f →
    flip a ∉ Short.alphabet f := by decide +kernel

theorem pos_inj (n : ℕ) {i j : ℕ} :
    pos n i=pos n j → i=j := by
  unfold pos
  split <;> split <;> (try split) <;> (try split) <;> simp_all

inductive Step (n : ℕ) (L : ℕ→Letter) : V → Letter → V → Prop
  | petal {u v : Fin 22} {a} (h : petal u a=some v) :
      Step n L (.inl u) a (.inl v)
  | forward (i : ℕ) (hi : i<n) : Step n L (pos n i) (L i) (pos n (i+1))
  | backward (i : ℕ) (hi : i<n) : Step n L (pos n (i+1)) (flip (L i)) (pos n i)

theorem step_back {n L u v a} (h : Step n L u a v) : Step n L v (flip a) u := by
  cases h with
  | petal e => exact .petal (petal_back _ _ _ e)
  | forward i hi => exact .backward i hi
  | backward i hi => simpa using Step.forward i hi

theorem pos_before_inl {n i : ℕ} {u : Fin 22} (h : i<n)
    (e : pos n i=.inl u) : i=0 ∧ u=0 := by
  by_cases h0 : i=0 <;> simp_all [pos, Nat.ne_of_lt h]

theorem pos_after_inl {n i : ℕ} {u : Fin 22} (_h : i<n)
    (e : pos n (i+1)=.inl u) : i=n-1 ∧ u=9 := by
  by_cases hn : i+1=n
  · have hu : (9 : Fin 22)=u := by simpa [pos,hn,show n≠0 by omega] using e
    exact ⟨by omega,hu.symm⟩
  · simp [pos,hn] at e

theorem step_cases {n L u v a} (h : Step n L u a v) :
    (∃ s t, u=.inl s ∧ v=.inl t ∧ petal s a=some t) ∨
    (∃ i<n, u=pos n i ∧ v=pos n (i+1) ∧ a=L i) ∨
    (∃ i<n, u=pos n (i+1) ∧ v=pos n i ∧ a=flip (L i)) := by
  cases h with
  | petal e => exact Or.inl ⟨_,_,rfl,rfl,e⟩
  | forward i hi => exact Or.inr (Or.inl ⟨i,hi,rfl,rfl,rfl⟩)
  | backward i hi => exact Or.inr (Or.inr ⟨i,hi,rfl,rfl,rfl⟩)

private theorem left_missing {f n L} (hL : Legal f n L) (hn : 0<n) :
    petal 0 (L 0)=none :=
  (attachment_labels f _ (hL.1 0 hn) (fun h=> (hL.2.1 h).1) (fun h=> (hL.2.2 h).1)).1

private theorem right_missing {f n L} (hL : Legal f n L) (hn : 0<n) :
    petal 9 (flip (L (n-1)))=none :=
  (attachment_labels f _ (hL.1 (n-1) (by omega))
    (fun h=> (hL.2.1 h).2) (fun h=> (hL.2.2 h).2)).2

theorem step_functional {f n L} (hL : Legal f n L) {u v w a}
    (h : Step n L u a v) (k : Step n L u a w) : v=w := by
  rcases step_cases h with ⟨s,t,rfl,rfl,hs⟩ | ⟨i,hi,rfl,rfl,rfl⟩ | ⟨i,hi,rfl,rfl,rfl⟩
  · rcases step_cases k with ⟨z,r,ez,rfl,ht⟩ | ⟨j,hj,ej,rfl,rfl⟩ | ⟨j,hj,ej,rfl,rfl⟩
    · have := Sum.inl.inj ez
      subst z
      rw [hs] at ht
      cases ht
      rfl
    · obtain ⟨rfl,rfl⟩ := pos_before_inl hj ej.symm
      rw [left_missing hL hj] at hs
      cases hs
    · obtain ⟨eq,rfl⟩ := pos_after_inl hj ej.symm
      rw [eq,right_missing hL (by omega)] at hs
      cases hs
  · rcases step_cases k with ⟨s,t,es,rfl,hp⟩ | ⟨j,_,ej,rfl,_⟩ | ⟨j,hj,_,rfl,ea⟩
    · obtain ⟨rfl,rfl⟩ := pos_before_inl hi es
      rw [left_missing hL hi] at hp
      cases hp
    · rw [pos_inj n ej]
    · exact False.elim (separate_alphabet f _ (hL.1 j hj) (ea ▸ hL.1 i hi))
  · rcases step_cases k with ⟨s,t,es,rfl,hp⟩ | ⟨j,hj,_,rfl,ea⟩ | ⟨j,_,ej,rfl,_⟩
    · obtain ⟨eq,rfl⟩ := pos_after_inl hi es
      rw [eq,right_missing hL (by omega)] at hp
      cases hp
    · exact False.elim (separate_alphabet f _ (hL.1 i hi) (ea.symm ▸ hL.1 j hj))
    · have := pos_inj n ej
      have : i=j := by omega
      rw [this]

open Classical in
noncomputable def chooseEdge (n : ℕ) (L : ℕ→Letter) (u : V) (a : Letter) : Option V :=
  if h : ∃ v, Step n L u a v then some (Classical.choose h) else none

theorem chooseEdge_iff {f n L} (hL : Legal f n L) {u v a} :
    chooseEdge n L u a=some v ↔ Step n L u a v := by
  classical
  unfold chooseEdge
  split
  · rename_i e
    constructor
    · intro h; cases h; exact Classical.choose_spec e
    · intro h
      exact congrArg some (step_functional hL (Classical.choose_spec e) h)
  · rename_i e
    simp only [reduceCtorEq, false_iff]
    exact fun h => e ⟨v,h⟩

noncomputable def graph {f n L} (hL : Legal f n L) : Graph V where
  edge := chooseEdge n L
  back h := (chooseEdge_iff hL).mpr (step_back ((chooseEdge_iff hL).mp h))

open Lean in
run_cmd do
  for d in [``petal_back,``pos_inj,``step_back,``step_functional,``chooseEdge_iff,``graph] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Long
