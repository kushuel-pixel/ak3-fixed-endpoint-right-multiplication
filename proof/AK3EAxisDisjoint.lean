import AK3EAxisPlacement
import AK3ESignedBridge

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops
open FreeGroup (mk IsReduced)

def AcceptedPair (x y : Verify.F) : Prop :=
  ∃ (Z : Type) (G : Graph Z) (root : Z) (c : Verify.F),
    NoSignedLoops G ∧ conjugate c⁻¹ x∈loops G root ∧ conjugate c⁻¹ y∈loops G root

theorem pair_of_loops {Z : Type} {G : Graph Z} {root x y}
    (S : NoSignedLoops G) (X : x∈loops G root) (Y : y∈loops G root) : AcceptedPair x y := by
  refine ⟨Z,G,root,1,S,?_,?_⟩
  · simpa [conjugate] using X
  · simpa [conjugate] using Y

theorem pair_conjugate {a b : Verify.F} (P : AcceptedPair a b) (c : Verify.F) :
    AcceptedPair (conjugate c a) (conjugate c b) := by
  obtain ⟨Z,G,u,h,N,A,B⟩ := P
  have e : (c*h)⁻¹*c=h⁻¹ := by group
  refine ⟨Z,G,u,c*h,N,?_,?_⟩
  · simpa only [conjugate_combine,e] using A
  · simpa only [conjugate_combine,e] using B

theorem lift_closure_pair {Z : Type} {G : Graph Z} {u : Z} {c a b}
    (A : conjugate c⁻¹ a∈loops G u) (B : conjugate c⁻¹ b∈loops G u) :
    ∀ g∈Subgroup.closure ({a,b} : Set Verify.F), conjugate c⁻¹ g∈loops G u := by
  have h : Subgroup.closure ({a,b} : Set Verify.F) ≤
    (loops G u).comap (MulAut.conj c⁻¹).toMonoidHom := by
    apply (Subgroup.closure_le _).2
    intro g hg
    have e : g=a ∨ g=b := hg
    rcases e with rfl | rfl
    · exact A
    · exact B
  exact fun g m => h m

theorem acceptedPair_no_signed {a b g c : Verify.F} (P : AcceptedPair a b)
    (M : g∈Subgroup.closure ({a,b} : Set Verify.F)) {w : Word} (hn : w≠[])
    {σ : Fin 2→Bool} (sg : Signed σ w) : (mk w : Verify.F)≠conjugate c g := by
  obtain ⟨Z,G,u,k,N,A,B⟩ := P
  have gg := lift_closure_pair A B g M
  have R := signed_cyclic_conjugate_forbidden G N gg hn sg (c:=c*k)
  intro e
  apply R
  rw [e]
  unfold conjugate
  group

theorem trimmed_nonempty_pair {Z : Type} {G : Graph Z} (H : NoSignedLoops G)
    (U V : CyclicRead G) {d : Word} (red : IsReduced d) (nz : d≠[])
    (missingU : ∀ a q, d=a::q → ¬ Germ U.word a)
    (missingV : ∀ p a, d=p++[flip a] → ¬ Germ V.word a) :
    AcceptedPair U.value (wordConjugate d V.value) := by
  have HX : NoSignedLoops (graph U.reduced) := noSigned_cycle U.reduced
    (fun σ sg => H σ U.vertex U.word U.nonempty sg U.path)
  have HY : NoSignedLoops (graph V.reduced) := noSigned_cycle V.reduced
    (fun σ sg => H σ V.vertex V.word V.nonempty sg V.path)
  have L : ∀ a q, d=a::q → (graph U.reduced).edge 0 a=none := by
    intro a q he
    cases E : (graph U.reduced).edge 0 a with
    | none => rfl
    | some u => exact False.elim (missingU a q he (cycle_germ U.reduced E))
  have R : ∀ p a, d=p++[flip a] → (graph V.reduced).edge 0 a=none := by
    intro p a he
    cases E : (graph V.reduced).edge 0 a with
    | none => rfl
    | some u => exact False.elim (missingV p a he (cycle_germ V.reduced E))
  obtain ⟨D⟩ := arbitrary_signed_bridge HY 0 d HX 0 nz red L R
  have LU := walk_hom D.left_hom (head_read U.reduced)
  have RV := walk_hom D.right_hom (head_read V.reduced)
  apply pair_of_loops D.no_signed (raw_loop _ LU)
  have C := walk_join D.graph (walk_join D.graph D.path RV) (walk_inv D.graph D.path)
  have m := raw_loop D.graph C
  change mk ((d++V.word)++FreeGroup.invRev d)∈loops D.graph (D.left 0) at m
  convert m using 1
  unfold wordConjugate conjugate CyclicRead.value
  rw [FreeGroup.mul_mk,FreeGroup.inv_mk,FreeGroup.mul_mk]

theorem empty_same_source {Z : Type} {G : Graph Z} (H : NoSignedLoops G)
    (U V : CyclicRead G) (E : U.vertex=V.vertex) :
    AcceptedPair U.value V.value := by
  apply pair_of_loops H (raw_loop _ U.path)
  rw [E]
  exact raw_loop _ V.path

/-- After shortening any relative word, the only branch still to treat
for a signed enclosure is the zero connector with distinct source starts. -/
theorem to_distinct_aligned {Z : Type} {G : Graph Z} (H : NoSignedLoops G)
    (U V : CyclicRead G) (d : Word) (red : IsReduced d)
    (leftAligned : ∀ (U' V' : CyclicRead G), SameVisits U U' → SameVisits V V' →
      U'.vertex≠V'.vertex → AcceptedPair U'.value V'.value) :
    AcceptedPair U.value (wordConjugate d V.value) := by
  obtain ⟨A,B,e,k,S,C,UA,VB⟩ := normalize_connector U V d red
  have P : AcceptedPair A.value (wordConjugate e B.value) := by
    rcases S.2.2 with zero | ⟨nonempty,left,right⟩
    · subst e
      have goal : wordConjugate [] B.value=B.value := by
        change conjugate 1 B.value=B.value
        simp [conjugate]
      rw [goal]
      by_cases eq : A.vertex=B.vertex
      · exact empty_same_source H A B eq
      · exact leftAligned A B UA VB eq
    · exact trimmed_nonempty_pair H A B S.1 nonempty left right
  exact C.1 ▸ C.2 ▸ pair_conjugate P k

open Lean in
run_cmd do
  for d in [``pair_conjugate,``acceptedPair_no_signed,``trimmed_nonempty_pair,``empty_same_source,
      ``to_distinct_aligned] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
