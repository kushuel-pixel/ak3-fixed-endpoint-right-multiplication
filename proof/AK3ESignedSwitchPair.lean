import AK3ESignedSwitch

namespace AK3.ESymbolic.Switch
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

theorem step_distinct {f n L u v p q a} (hL : Legal f n L)
    (l : Step n L u a p) (r : Step n L v a q) (neq : u≠v) : p≠q := by
  rintro rfl
  exact neq (step_functional hL (step_back l) (step_back r))

theorem after_same {n L d a b v w} (hL : Legal 2 n L)
    (A : After n L d a v) (E : Step n L v b w) (ne : b≠flip a)
    (S : sign b=d) : After n L d b w := by
  rcases step_split E with P | ⟨e,B⟩
  · obtain ⟨p,q,ep,eq,hp⟩ := P
    apply Or.inr
    refine ⟨p,q,eq,?_,S,hp⟩
    rcases A with ⟨u,h⟩ | ⟨s,t,et,hd,ha,hs⟩
    · cases d
      · obtain ⟨j,hj,_,ej,_⟩ := h
        have r := (pos_before_inl hj (ej.symm.trans ep)).2
        cases r
        rfl
      · obtain ⟨j,hj,_,ej,_⟩ := h
        have r := (pos_after_inl hj (ej.symm.trans ep)).2
        cases r
        rfl
    · have r : p=t := Sum.inl.inj (ep.symm.trans et)
      rw [r]
      exact (petal_arrival d s t a hd ha hs).1
  · cases e
    · exact (after_bridge_edge hL A (e:=true) B ne).2
    · exact (after_bridge_edge hL A (e:=false) B ne).2

theorem pair_follow {n L d a u v p q w} (hL : Legal 2 n L)
    (U : After n L d a u) (V' : After n L d a v) (neq : u≠v)
    (left : Walk (Step n L) u w p) (right : Walk (Step n L) v w q)
    (red : NoBack (a::w)) : ∀ b∈w, sign b=d := by
  induction w generalizing a u v with
  | nil => simp
  | cons b w ih =>
    cases left with
    | cons ls lt =>
      cases right with
      | cons rs rt =>
        have hnot := noBack_pair red
        have S : sign b=d := by
          by_contra bad
          have L0 := (first_switch hL U ls hnot).resolve_left (fun H => bad H.1)
          have R0 := (first_switch hL V' rs hnot).resolve_left (fun H => bad H.1)
          exact neq (L0.trans R0.symm)
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact S
        · exact ih (after_same hL U ls hnot S) (after_same hL V' rs hnot S)
            (step_distinct hL ls rs neq) lt rt (noBack_tail red) c hc

open Lean in
run_cmd do
  for d in [``step_distinct,``after_same,``pair_follow] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Switch
