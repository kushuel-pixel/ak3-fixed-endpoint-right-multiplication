import AK3EAxisRebase

namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup (mk IsReduced)
open AK3.ESymbolic.Overlap (Visits rotates_visit)

def SameVisits {Z : Type} {G : Graph Z} (U V : CyclicRead G) : Prop :=
  ∀ v, Visits G U.vertex U.word v ↔ Visits G V.vertex V.word v

theorem sameVisits_rotate {Z : Type} {G : Graph Z} {U V : CyclicRead G} {p q : Word}
    (Ueq : U.word=p++q) (Veq : V.word=q++p) (P : G.walk U.vertex p=some V.vertex) :
    SameVisits U V := by
  have Q : G.walk V.vertex q=some U.vertex := by
    have H := U.path
    rw [Ueq,walk_append,P] at H
    exact H
  intro v
  rw [Ueq,Veq]
  exact ⟨rotates_visit G Q P,rotates_visit G P Q⟩

def conjugate (a b : Verify.F) : Verify.F := a*b*a⁻¹
def wordConjugate (d : Word) (v : Verify.F) : Verify.F := conjugate (mk d) v

theorem conjugate_combine (a b h : Verify.F) :
    conjugate a (conjugate b h)=conjugate (a*b) h := by unfold conjugate; group

theorem wordConjugate_append (a b : Word) (h : Verify.F) :
    wordConjugate (a++b) h=conjugate (mk a) (wordConjugate b h) := by
  unfold wordConjugate
  rw [conjugate_combine,FreeGroup.mul_mk]

theorem cancel_tail (p : Word) (b : Letter) (h : Verify.F) :
    wordConjugate (p++[b]) (conjugate (mk [flip b]) h)=wordConjugate p h := by
  have inverse : (mk [flip b] : Verify.F)=(mk [b])⁻¹ := by rw [FreeGroup.inv_mk,inv_single]
  rw [wordConjugate_append,inverse]
  unfold wordConjugate conjugate
  group

def Trimmed {Z : Type} {G : Graph Z} (U V : CyclicRead G) (d : Word) : Prop :=
  d=[] ∨
  (d≠[] ∧ (∀ a q, d=a::q → ¬ Germ U.word a) ∧
    (∀ p a, d=p++[flip a] → ¬ Germ V.word a))

/-- Strip connector letters that agree with a cycle germ. The proof records
both actual source-read vertex sets and a single free-group gauge for the
entire pair. No Cayley tree or shortest double-coset oracle is assumed. -/
theorem normalize_connector {Z : Type} {G : Graph Z} (U V : CyclicRead G) (d : Word)
    (red : IsReduced d) :
    ∃ (U' V' : CyclicRead G) (d' : Word) (c : Verify.F),
      (IsReduced d' ∧ d'.length≤d.length ∧ Trimmed U' V' d') ∧
      (U.value=conjugate c U'.value ∧
       wordConjugate d V.value=conjugate c (wordConjugate d' V'.value)) ∧
      SameVisits U U' ∧ SameVisits V V' := by
  classical
  cases E : d with
  | nil =>
    exact ⟨U,V,[],1,⟨E ▸ red,by simp,Or.inl rfl⟩,⟨by simp [conjugate],by simp [conjugate]⟩,
      fun _=>Iff.rfl,fun _=>Iff.rfl⟩
  | cons a tail =>
    have red' : IsReduced (a::tail) := E ▸ red
    by_cases left : Germ U.word a
    · obtain ⟨A,_,AU,p,q,ue,ae,P⟩ := germ_rebase U left
      have R : IsReduced tail := List.IsChain.tail red'
      obtain ⟨B,C,e,k,res,val,s1,s2⟩ := normalize_connector A V tail R
      have val1 := AU.trans (congrArg (conjugate (mk [a])) val.1)
      change U.value=conjugate (mk [a]) (conjugate k B.value) at val1
      rw [conjugate_combine] at val1
      have val2 : wordConjugate (a::tail) V.value = conjugate (mk [a]*k) (wordConjugate e C.value) := by
        change wordConjugate ([a]++tail) V.value=_
        rw [wordConjugate_append,val.2,conjugate_combine]
      exact ⟨B,C,e,mk [a]*k,⟨res.1,by simp only [List.length_cons]; omega,res.2.2⟩,
        ⟨val1,val2⟩,fun u=>(sameVisits_rotate ue ae P u).trans (s1 u),s2⟩
    · let full : Word := a::tail
      let p := full.dropLast
      let b := full.getLast (by simp [full])
      have end' : full=p++[b] := (List.dropLast_concat_getLast (by simp [full])).symm
      by_cases right : Germ V.word (flip b)
      · obtain ⟨A,_,AU,x,y,ve,ae,P⟩ := germ_rebase V right
        have R : IsReduced p := by
          have r : IsReduced (p++[b]) := end' ▸ red'
          exact List.IsChain.prefix r (List.prefix_append _ _)
        have le' : p.length < (a::tail).length := by
          have h := congrArg List.length end'
          simp only [List.length_append,List.length_cons,List.length_nil] at h
          change (a::tail).length=p.length+1 at h
          omega
        obtain ⟨B,C,e,k,res,val,s1,s2⟩ := normalize_connector U A p R
        have val2 : wordConjugate (a::tail) V.value=conjugate k (wordConjugate e C.value) := by
          change wordConjugate full V.value=_
          change V.value=conjugate (mk [flip b]) A.value at AU
          rw [end',AU,cancel_tail]
          exact val.2
        exact ⟨B,C,e,k,⟨res.1,by omega,res.2.2⟩,⟨val.1,val2⟩,s1,
          fun u=>(sameVisits_rotate ve ae P u).trans (s2 u)⟩
      · refine ⟨U,V,a::tail,1,⟨red',le_rfl,Or.inr ⟨by simp,?_,?_⟩⟩,
          ⟨by simp [conjugate],by simp [conjugate]⟩,fun _=>Iff.rfl,fun _=>Iff.rfl⟩
        · intro a' q H
          have e := (List.cons.inj H).1
          simpa only [←e] using left
        · intro p' a' H
          have ec : b=flip a' := by
            have hh := congrArg List.getLast? (end'.symm.trans H)
            simpa only [List.getLast?_concat,Option.some.injEq] using hh
          rw [ec,AK3.Terminal.SPSM.E3Graph.flip_flip] at right
          exact right
termination_by d.length
decreasing_by
  all_goals simp_all only [List.length_cons]
  all_goals omega

open Lean in
run_cmd do
  for d in [``sameVisits_rotate,``cancel_tail,``normalize_connector] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
