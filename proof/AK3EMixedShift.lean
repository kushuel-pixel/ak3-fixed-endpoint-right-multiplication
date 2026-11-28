import AK3EMixedPetal
namespace AK3.ESymbolic.Mixed
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

theorem pure_prefix_shift {α : Type} {c : α} {w p q : List α}
    (h : w=p++q) (short : q=w.take q.length) (hp : p≠[])
    (pure : ∀ a∈p, a=c) : ∀ a∈w, a=c := by
  have lengthP : 0 < p.length := by
    have hz : p.length ≠ 0 := fun e => hp (List.length_eq_zero_iff.mp e)
    omega
  have go : ∀ (i : ℕ) (hi : i < w.length), w[i]=c := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hl : w.length=p.length+q.length := by rw [h,List.length_append]
      by_cases ei : i < p.length
      · have equiv : w[i]=p[i] := by
          have E := congrArg (fun t : List α => t[i]?) h
          rw [List.getElem?_eq_getElem hi, List.getElem?_append_left ei,
            List.getElem?_eq_getElem ei] at E
          exact Option.some.inj E
        exact equiv.trans (pure _ (List.getElem_mem _))
      · let j := i-p.length
        have hjq : j < q.length := by dsimp [j]; omega
        have hjw : j < w.length := by omega
        have hji : j < i := by dsimp [j]; omega
        have equiv : w[i]=q[j] := by
          have E := congrArg (fun t : List α => t[i]?) h
          rw [List.getElem?_eq_getElem hi, List.getElem?_append_right (by omega)] at E
          exact Option.some.inj (E.trans (List.getElem?_eq_getElem hjq))
        have equiv' : q[j]=w[j] := by
          have E := congrArg (fun t : List α => t[j]?) short
          rw [List.getElem?_eq_getElem hjq,List.getElem?_take,ite_eq_left hjq,
            List.getElem?_eq_getElem hjw] at E
          exact Option.some.inj E
        exact equiv.trans (equiv'.trans (ih j hji hjw))
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  exact go i hi

theorem pure_suffix_shift {α : Type} {c : α} {w p q : List α}
    (h : w=p++q) (short : p=w.drop q.length) (hq : q≠[])
    (pure : ∀ a∈q, a=c) : ∀ a∈w, a=c := by
  have hh : w.reverse=q.reverse++p.reverse := by rw [h,List.reverse_append]
  have len : p.length=w.length-q.length := by rw [h,List.length_append]; omega
  have eq : p.reverse=w.reverse.take p.reverse.length := by
    rw [List.length_reverse,len,←List.reverse_drop,←short]
  have pp : q.reverse≠[] := by simpa using hq
  have h' := pure_prefix_shift hh eq pp (fun a hip => pure a (List.mem_reverse.mp hip))
  exact fun a ha => h' a (List.mem_reverse.mpr ha)

theorem pure_signed_true_word {f : Family} {w : Word}
    (p : Pure f w) (hm : other f∈w) : False := by
  have d : ∀ f, other f≠main f := by decide +kernel
  exact d f (p _ hm)

open Lean in
run_cmd do
  for d in [``pure_prefix_shift,``pure_suffix_shift,``pure_signed_true_word] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Mixed
