import AK3EAxisMixedAlignment

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Letter)
open AK3.Terminal.SPSM.E3Graph

theorem orient_germ {Z} {G : Graph Z} (U : CyclicRead G) {a : Letter}
    (h : Germ U.word a) :
    ∃ V : CyclicRead G, V.vertex=U.vertex ∧ V.word.head?=some a ∧
      SameVisits U V ∧ (V.value=U.value ∨ V.value=U.value⁻¹) := by
  rcases h with e | e
  · exact ⟨U,rfl,e,fun _=>Iff.rfl,Or.inl rfl⟩
  · refine ⟨U.reverse,rfl,?_,?_,Or.inr (reverse_value U)⟩
    · change (FreeGroup.invRev U.word).head?=some a
      simp [Theta.reverse_head,e,AK3.Terminal.SPSM.E3Graph.flip_flip]
    · intro v
      exact reverse_visits U v

theorem pair_inv_left {a b : Verify.F} (P : AcceptedPair a b) : AcceptedPair a⁻¹ b := by
  obtain ⟨Z,G,v,c,H,A,B⟩ := P
  refine ⟨Z,G,v,c,H,?_,B⟩
  have e : conjugate c⁻¹ a⁻¹=(conjugate c⁻¹ a)⁻¹ := by unfold conjugate; group
  rw [e]
  exact (loops G v).inv_mem A

theorem pair_inv_right {a b : Verify.F} (P : AcceptedPair a b) : AcceptedPair a b⁻¹ := by
  obtain ⟨Z,G,v,c,H,A,B⟩ := P
  refine ⟨Z,G,v,c,H,A,?_⟩
  have e : conjugate c⁻¹ b⁻¹=(conjugate c⁻¹ b)⁻¹ := by unfold conjugate; group
  rw [e]
  exact (loops G v).inv_mem B

theorem pair_unorient {a b x y : Verify.F} (P : AcceptedPair x y)
    (A : x=a ∨ x=a⁻¹) (B : y=b ∨ y=b⁻¹) : AcceptedPair a b := by
  have R : AcceptedPair a y := by
    rcases A with rfl | rfl
    · exact P
    · simpa using pair_inv_left P
  rcases B with rfl | rfl
  · exact R
  · simpa using pair_inv_right R

open Lean in
run_cmd do
  for d in [``orient_germ,``pair_inv_left,``pair_inv_right,``pair_unorient] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
