import AK3EAxisCyclicCore

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup (mk invRev IsReduced IsCyclicallyReduced)
open AK3.ESymbolic.Long (NoBack)

theorem good_of_no_cancel {a b : Letter} (H : b≠flip a) (e : a.1=b.1) : a.2=b.2 := by
  rcases a with ⟨x,s⟩
  rcases b with ⟨y,t⟩
  change x=y at e
  subst y
  cases s <;> cases t <;> first | rfl | exact False.elim (H rfl)

theorem reduced_of_noBack {w : Word} (H : NoBack w) : IsReduced w := by
  induction w with
  | nil => exact IsReduced.nil
  | cons a w ih =>
    cases w with
    | nil => exact IsReduced.singleton
    | cons b w =>
      obtain ⟨A,R⟩ := List.isChain_cons_cons.mp H
      exact FreeGroup.isReduced_cons_cons.mpr ⟨good_of_no_cancel A,ih R⟩

theorem cyclic_of_square {w : Word} (H : NoBack (w++w)) : IsCyclicallyReduced w := by
  have A := List.isChain_append.mp H
  exact ⟨reduced_of_noBack A.1,fun a ah b bh => good_of_no_cancel (A.2.2 a ah b bh)⟩

theorem cyclic_inverse {w : Word} (R : IsCyclicallyReduced w) : IsCyclicallyReduced (invRev w) := by
  have red := Overlap.noBack_of_reduced R.1
  have H : NoBack (w++w) := List.isChain_append.mpr
    ⟨red,red,fun a ha b hb => Overlap.good_letters_no_cancel (R.2 a ha b hb)⟩
  apply cyclic_of_square
  simpa only [FreeGroup.invRev_append] using Switch.noBack_inverse H

def CyclicRead.reverse {Z : Type} {G : Graph Z} (U : CyclicRead G) : CyclicRead G :=
  ⟨U.vertex,invRev U.word,Theta.nonempty_inv U.nonempty,cyclic_inverse U.reduced,walk_inv G U.path⟩

theorem reverse_value {Z : Type} {G : Graph Z} (U : CyclicRead G) :
    U.reverse.value=U.value⁻¹ := by
  change (mk (invRev U.word) : Verify.F) = (mk U.word)⁻¹
  rw [FreeGroup.inv_mk]

theorem reverse_visits {Z : Type} {G : Graph Z} (U : CyclicRead G) :
    SameVisits U U.reverse := by
  intro w
  exact ⟨fun h => by simpa only [CyclicRead.reverse,FreeGroup.invRev_invRev] using
      (Overlap.inverse_visit G (walk_inv G U.path) (by simpa only [FreeGroup.invRev_invRev] using h)),
    fun h => Overlap.inverse_visit G U.path h⟩

theorem back_rebase {Z : Type} {G : Graph Z} (U : CyclicRead G) {shared rest : Word}
    (E : invRev U.word=shared++rest) :
    ∃ A : CyclicRead G, A.word=invRev shared++invRev rest ∧
      G.walk U.vertex shared=some A.vertex ∧
      U.value=conjugate (mk shared) A.value ∧ SameVisits U A := by
  have eu : U.word=invRev rest++invRev shared := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using congrArg invRev E
  obtain ⟨A,P,eq,_⟩ := value_prefix_conj U eu
  refine ⟨A,eq,?_,?_,sameVisits_rotate eu eq P⟩
  · have Q := U.path
    rw [eu,walk_append,P] at Q
    change G.walk A.vertex (invRev shared)=some U.vertex at Q
    simpa only [FreeGroup.invRev_invRev] using walk_inv G Q
  · change (mk U.word : Verify.F)=conjugate (mk shared) (mk A.word)
    rw [eu,eq]
    unfold conjugate
    rw [←FreeGroup.mul_mk (L₁:=invRev rest) (L₂:=invRev shared),
      ←FreeGroup.mul_mk (L₁:=invRev shared) (L₂:=invRev rest),
      ←FreeGroup.inv_mk,←FreeGroup.inv_mk]
    group

open Lean in
run_cmd do
  for d in [``cyclic_inverse,``reverse_value,``reverse_visits,``back_rebase] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
