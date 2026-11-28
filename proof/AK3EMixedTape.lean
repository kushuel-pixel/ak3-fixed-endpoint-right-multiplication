import AK3EMixedTrack
import AK3EMixedShift

namespace AK3.ESymbolic.Mixed
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

def tape (f : Family) (w : Word) (j : Nat) : Letter := (w[j]?).getD (main f)

theorem tape_eq {f w j} (h : j < List.length w) : tape f w j=w[j] := by
  simp [tape,List.getElem?_eq_getElem h]

theorem tape_legal {f w} (h : Signed f w)
    (hl : w.head?=some (main f)) (hr : w.getLast?=some (main f)) :
    Legal (family f) w.length (tape f w) := by
  have H0 : tape f w 0=main f := by simp [tape,←List.head?_eq_getElem?,hl]
  have H1 : tape f w (w.length-1)=main f := by simp [tape,←List.getLast?_eq_getElem?,hr]
  exact legal_of_tape (fun j hj => tape_eq hj ▸ h _ (List.getElem_mem hj)) H0 H1

theorem trace_is_slice {f w u v b}
    (R : Walk (BridgeStep w.length (tape f w) false) u b v) {i}
    (E : u=pos w.length i) : b=(w.drop i).take b.length := by
  induction R generalizing i with
  | nil => simp
  | cons he ht ih =>
    obtain ⟨j,hj,ej,et,rfl⟩ := he
    have ij := pos_inj w.length (E.symm.trans ej)
    subst i
    rw [List.drop_eq_getElem_cons hj,List.length_cons,List.take_succ_cons,tape_eq hj]
    exact congrArg (fun l => w[j]::l) (ih et)

theorem trace_full_bridge {f w} (hL : Legal (family f) w.length (tape f w))
    {i : Nat} (hi : i≤w.length) :
    (graph hL).walk (pos w.length i) (w.drop i)=some (pos w.length w.length) := by
  by_cases hn : i < w.length
  · rw [List.drop_eq_getElem_cons hn]
    have he := (chooseEdge_iff hL).mpr (Step.forward i hn)
    rw [tape_eq hn] at he
    change (chooseEdge w.length (tape f w) (pos w.length i) w[i]).bind
        (fun t => (graph hL).walk t (w.drop (i+1)))=some (pos w.length w.length)
    rw [he]
    exact trace_full_bridge hL (by omega)
  · have e : i=w.length := by omega
    subst i
    simp [Graph.walk]
termination_by w.length-i
decreasing_by omega

theorem prefix_is_collar {n i u p}
    (P : Walk PetalStep u p (pos n i)) (hne : p≠[]) (io : i < n) :
    i=0 ∧ ∃ s, u=.inl s ∧ petalGraph.walk s p=some 0 := by
  obtain ⟨s,t,hs,ht⟩ := petal_walk_ends P hne
  obtain ⟨hi',rfl⟩ := pos_before_inl io ht
  exact ⟨hi',s,hs,petal_walk_eval P hs ht⟩

theorem suffix_is_collar {n j v q} (hj : j≤n)
    (P : Walk PetalStep (pos n j) q v) (hne : q≠[]) (jp : 0 < j) :
    j=n ∧ ∃ t, v=.inl t ∧ petalGraph.walk 9 q=some t := by
  obtain ⟨s,t,hs,ht⟩ := petal_walk_ends P hne
  rcases coordinate_at_petal hj hs with h | ⟨e,rfl⟩
  · omega
  · exact ⟨e,t,ht,petal_walk_eval P hs ht⟩

open Lean in
run_cmd do
  for d in [``tape_legal,``trace_is_slice,``trace_full_bridge,``prefix_is_collar,``suffix_is_collar] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Mixed
