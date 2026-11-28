import AK3EAxisDisjoint

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops
open FreeGroup (mk IsCyclicallyReduced reduceCyclically isReduced_toWord)

theorem extract_core {Z : Type} (G : Graph Z) {u : Z} {a : Verify.F} (H : a∈loops G u) (nz : a≠1) :
    ∃ U : CyclicRead G, U.word=reduceCyclically a.toWord ∧
      a=conjugate (mk (reduceCyclically.conjugator a.toWord)) U.value := by
  have ga : a=conjugate (mk (reduceCyclically.conjugator a.toWord)) (mk (reduceCyclically a.toWord)) := by
    unfold conjugate
    rw [FreeGroup.inv_mk,FreeGroup.mul_mk,FreeGroup.mul_mk,
      reduceCyclically.conj_conjugator_reduceCyclically,FreeGroup.mk_toWord]
  have ne : reduceCyclically a.toWord≠[] := by
    intro e
    rw [e] at ga
    have c : conjugate (mk (reduceCyclically.conjugator a.toWord)) (mk [])=1 := by
      change conjugate (mk (reduceCyclically.conjugator a.toWord)) 1=1
      unfold conjugate
      group
    exact nz (ga.trans c)
  obtain ⟨v,run⟩ := loop_cyclic_core G H
  let U : CyclicRead G :=
    ⟨v,reduceCyclically a.toWord,ne,reduceCyclically.isCyclicallyReduced isReduced_toWord,run⟩
  exact ⟨U,rfl,ga⟩

theorem relative_conjugates {b s t : Verify.F} :
    conjugate s (conjugate (s⁻¹*t) b)=conjugate t b := by
  unfold conjugate
  group

/-- The general independent-conjugation problem reduces to exactly the
distinct, already aligned cyclic-read branch. The original subgroup's
two nonzero rows and the actual core words are retained in its interface. -/
theorem reduce_independent_conjugations {Z : Type} {G : Graph Z} {u : Z}
    (NS : NoSignedLoops G) {x y : Verify.F}
    (X : x∈loops G u) (Y : y∈loops G u) (xn : x≠1) (yn : y≠1)
    (distinctAligned : ∀ (X0 Y0 A B : CyclicRead G),
      X0.word=reduceCyclically x.toWord → Y0.word=reduceCyclically y.toWord →
      SameVisits X0 A → SameVisits Y0 B → A.vertex≠B.vertex →
      AcceptedPair A.value B.value)
    (s t : Verify.F) :
    AcceptedPair (conjugate s x) (conjugate t y) := by
  obtain ⟨U,uw,ue⟩ := extract_core G X xn
  obtain ⟨V,vw,ve⟩ := extract_core G Y yn
  let p := s * mk (reduceCyclically.conjugator x.toWord)
  let q := t * mk (reduceCyclically.conjugator y.toWord)
  let d := (p⁻¹*q).toWord
  have E := to_distinct_aligned NS U V d isReduced_toWord
    (fun A B UA VB Z => distinctAligned U V A B uw vw UA VB Z)
  have ee := pair_conjugate E p
  have he1 : conjugate s x=conjugate p U.value := by
    rw [ue,conjugate_combine]
  have he2 : conjugate t y=conjugate p (wordConjugate d V.value) := by
    rw [ve,conjugate_combine]
    have dk : (mk d : Verify.F)=p⁻¹*q := FreeGroup.mk_toWord
    unfold wordConjugate
    rw [dk,relative_conjugates]
  exact he1 ▸ he2 ▸ ee

open Lean in
run_cmd do
  for d in [``extract_core,``relative_conjugates,``reduce_independent_conjugations] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
