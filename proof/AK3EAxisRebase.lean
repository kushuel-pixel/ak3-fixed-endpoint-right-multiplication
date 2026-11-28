import AK3EAxisCycle

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup (mk IsCyclicallyReduced)

structure CyclicRead {V : Type} (G : Graph V) where
  vertex : V
  word : Word
  nonempty : word≠[]
  reduced : IsCyclicallyReduced word
  path : G.walk vertex word=some vertex

def CyclicRead.value {V : Type} {G : Graph V} (U : CyclicRead G) : Verify.F := FreeGroup.mk U.word

def Germ (w : Word) (a : Letter) : Prop := w.head?=some a ∨ w.getLast?=some (flip a)

theorem cycle_germ {w a v} (R : IsCyclicallyReduced w) (E : (graph R).edge 0 a=some v) :
    Germ w a := by
  rcases actual_root_germs R E with a | b
  · exact Or.inl a.symm
  · exact Or.inr b.symm

theorem germ_rebase {V : Type} {G : Graph V} (U : CyclicRead G) {a : Letter} (E : Germ U.word a) :
    ∃ U' : CyclicRead G, G.edge U.vertex a=some U'.vertex ∧
      U.value=mk [a]*U'.value*(mk [a])⁻¹ ∧
      ∃ p q : Word, U.word=p++q ∧ U'.word=q++p ∧ G.walk U.vertex p=some U'.vertex := by
  rcases E with F | B
  · cases h : U.word with
    | nil => simp [h] at F
    | cons b rest =>
      have eq : b=a := by simpa [h] using F
      subst b
      have r : IsCyclicallyReduced ([a]++rest) := by simpa only [h,List.singleton_append] using U.reduced
      have rd := cyclic_swap [a] rest r
      have path : G.walk U.vertex ([a]++rest)=some U.vertex := by simpa only [h,List.singleton_append] using U.path
      obtain ⟨t,A,B⟩ := walk_split G path
      let U' : CyclicRead G := ⟨t,rest++[a],by simp,rd,walk_join G B A⟩
      refine ⟨U',by simpa [Graph.walk] using A,?_,[a],rest,rfl,rfl,A⟩
      dsimp [CyclicRead.value,U']
      rw [h]
      change (mk ([a]++rest) : Verify.F)=mk [a]*mk (rest++[a])*(mk [a])⁻¹
      rw [←FreeGroup.mul_mk (L₁:=[a]) (L₂:=rest),←FreeGroup.mul_mk (L₁:=rest) (L₂:=[a])]
      group
  · obtain ⟨before,H⟩ := List.getLast?_eq_some_iff.mp B
    have r : IsCyclicallyReduced (before++[flip a]) := H ▸ U.reduced
    have rd := cyclic_swap before [flip a] r
    have path : G.walk U.vertex (before++[flip a])=some U.vertex := H ▸ U.path
    obtain ⟨t,A,B⟩ := walk_split G path
    let U' : CyclicRead G := ⟨t,[flip a]++before,by simp,rd,walk_join G B A⟩
    refine ⟨U',?_,?_,before,[flip a],H,rfl,A⟩
    · have e : G.edge t (flip a)=some U.vertex := by simpa [Graph.walk] using B
      simpa using G.back e
    · have inv : (mk [flip a] : Verify.F) = (mk [a])⁻¹ := by rw [FreeGroup.inv_mk,inv_single]
      change (mk U.word : Verify.F) = mk [a] * mk ([flip a]++before) * (mk [a])⁻¹
      rw [H,←FreeGroup.mul_mk (L₁:=before) (L₂:=[flip a]),←FreeGroup.mul_mk (L₁:=[flip a]) (L₂:=before),inv]
      group

theorem value_prefix_conj {V : Type} {G : Graph V} (U : CyclicRead G) {p q : Word}
    (E : U.word=p++q) :
    ∃ U' : CyclicRead G, G.walk U.vertex p=some U'.vertex ∧
      U'.word=q++p ∧ U.value=mk p*U'.value*(mk p)⁻¹ := by
  have path : G.walk U.vertex (p++q)=some U.vertex := E ▸ U.path
  obtain ⟨t,P,Q⟩ := walk_split G path
  have red : IsCyclicallyReduced (p++q) := E ▸ U.reduced
  have n : q++p≠[] := by
    intro h
    obtain ⟨qa,pb⟩ := List.append_eq_nil_iff.mp h
    exact U.nonempty (by simp [E,qa,pb])
  let U' : CyclicRead G := ⟨t,q++p,n,cyclic_swap p q red,walk_join G Q P⟩
  refine ⟨U',P,rfl,?_⟩
  change (mk U.word : Verify.F) = mk p * mk (q++p) * (mk p)⁻¹
  rw [E,←FreeGroup.mul_mk (L₁:=p) (L₂:=q),←FreeGroup.mul_mk (L₁:=q) (L₂:=p)]
  group

open Lean in
run_cmd do
  for d in [``cycle_germ,``germ_rebase,``value_prefix_conj] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
