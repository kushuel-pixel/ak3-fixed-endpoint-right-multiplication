import AK3EOverlapRowExposure

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long
open FreeGroup (invRev)

def CyclicNoBack (w : Word) : Prop :=
  ∀ p q, w=p++q → NoBack (q++p)

def Visits {V : Type} (G : Graph V) (u : V) (w : Word) (site : V) : Prop :=
  ∃ p q, w=p++q ∧ G.walk u p=some site

theorem first_bridge_visits {f n L u t w d a}
    (hL : Legal f n L) (B : BridgeStep n L d u a t)
    (T : Walk (Step n L) t w u) (red : NoBack (a::w)) :
    ∃ p, OnSide (!d) p ∧ Visits (graph hL) u (a::w) p := by
  rcases split_first_petal T with Q | ⟨b,c,q,r,r',E,Q,P,_⟩
  · have F := bridge_uniform B Q red
    obtain ⟨i,j,_,_,ei,ej,H⟩ := bridge_motion F (by simp)
    have ij := pos_inj n (ei.symm.trans ej)
    simp only [List.length_cons] at H
    cases d <;> simp at H <;> omega
  · have rd : NoBack (a::b) := by
      have rr : NoBack ((a::b)++c::q) := by simpa only [E,List.cons_append] using red
      exact List.IsChain.prefix rr (List.prefix_append _ _)
    have F := bridge_uniform B Q rd
    obtain ⟨i,j,hi,hj,ei,ej,D⟩ := bridge_motion F (by simp)
    obtain ⟨s,s',er,_,_⟩ := P
    have coord := coordinate_at_petal hj (ej.symm.trans er)
    have hside : pside s= !d := by
      simp only [List.length_cons] at D
      rcases coord with p | p
      · cases d
        · simp at D; omega
        · rw [p.2]; rfl
      · cases d
        · rw [p.2]; rfl
        · simp at D; omega
    have Bstep : Step n L u a t := by
      cases d
      · obtain ⟨i,hi,rfl,rfl,rfl⟩ := B
        exact .forward i hi
      · obtain ⟨i,hi,rfl,rfl,rfl⟩ := B
        exact .backward i hi
    have toSteps : ∀ {u v a}, AnyBridge n L u a v → Step n L u a v := by
      rintro u v a ⟨d,h⟩
      cases d
      · obtain ⟨i,hi,rfl,rfl,rfl⟩ := h
        exact .forward i hi
      · obtain ⟨i,hi,rfl,rfl,rfl⟩ := h
        exact .backward i hi
    have z := walk_map (graph hL) id (fun e => (chooseEdge_iff hL).mpr (toSteps e)) Q
    have F0 : (graph hL).edge u a=some t := (chooseEdge_iff hL).mpr Bstep
    refine ⟨r,⟨s,er,hside⟩,a::b,c::q,by simp [E],?_⟩
    change ((graph hL).edge u a).bind (fun t' => (graph hL).walk t' b)=some r
    rw [F0]
    exact z

theorem rotates_visit {Z : Type} (G : Graph Z) {p q : Word} {u v t : Z}
    (P : G.walk u p=some v) (Q : G.walk v q=some u)
    (H : Visits G v (q++p) t) : Visits G u (p++q) t := by
  obtain ⟨l,r,e,A⟩ := H
  have A0 : l <+: q++p := ⟨r,e.symm⟩
  have B0 : q <+: q++p := List.prefix_append _ _
  by_cases h : l.length ≤ q.length
  · obtain ⟨m,eq⟩ := List.prefix_of_prefix_length_le A0 B0 h
    exact ⟨p++l,m,by simp only [←eq,List.append_assoc],walk_join _ P A⟩
  · obtain ⟨tail,eq⟩ := List.prefix_of_prefix_length_le B0 A0 (by omega)
    rw [←eq] at A
    rw [walk_append,Q] at A
    have e' : p=tail++r := List.append_cancel_left (by simpa only [←eq,List.append_assoc] using e)
    exact ⟨tail,r++q,by simp only [e',List.append_assoc],A⟩

theorem inverse_visit {Z : Type} (G : Graph Z) {w : Word} {u t : Z}
    (C : G.walk u w=some u) (H : Visits G u (invRev w) t) : Visits G u w t := by
  obtain ⟨p,q,E,P⟩ := H
  have H0 := congrArg invRev E
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append] at H0
  have rev := walk_inv G C
  rw [E,walk_append,P] at rev
  exact ⟨invRev q,invRev p,H0,walk_inv G rev⟩

def HasBridge {f n L} (hL : Legal f n L) (u : V) (w : Word) : Prop :=
  ∃ p a q s t d, w=p++[a]++q ∧ (graph hL).walk u p=some s ∧
    BridgeStep n L d s a t ∧ (graph hL).walk t q=some u

theorem closed_bridge_visits_both {f n L u w} (hL : Legal f n L)
    (red : CyclicNoBack w) (H : HasBridge hL u w) :
    ∃ l r, OnSide false l ∧ OnSide true r ∧
      Visits (graph hL) u w l ∧ Visits (graph hL) u w r := by
  obtain ⟨p,a,q,s,t,d,E,P,B,Q⟩ := H
  have Bstep : Step n L s a t := by
    cases d
    · obtain ⟨i,hi,rfl,rfl,rfl⟩ := B
      exact .forward i hi
    · obtain ⟨i,hi,rfl,rfl,rfl⟩ := B
      exact .backward i hi
  have C := track_to_walk hL (Walk.cons Bstep (.nil _))
  have wC : (graph hL).walk u w=some u := by
    rw [E]
    exact walk_join _ (walk_join _ P C) Q
  have ra : NoBack (a::(q++p)) := by
    have R := red p ([a]++q) (by simpa only [List.append_assoc] using E)
    simpa only [List.singleton_append,List.cons_append,List.nil_append] using R
  obtain ⟨R,Rs,Rv⟩ := first_bridge_visits hL B (asWalk hL (walk_join _ Q P)) ra
  have V1 : Visits (graph hL) u w R := by
    have H := rotates_visit (graph hL) P (walk_join _ C Q) Rv
    simpa only [E,List.append_assoc] using H
  have l : NoBack (flip a::(invRev p++invRev q)) := by
    have H := Switch.noBack_inverse (red (p++[a]) q E)
    simpa only [FreeGroup.invRev_append,inv_single,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using H
  obtain ⟨L',Ls,Lv⟩ := first_bridge_visits hL (step_bridge_inverse B)
    (asWalk hL (walk_join _ (walk_inv _ P) (walk_inv _ Q))) l
  have V2 : Visits (graph hL) u w L' := by
    have H := rotates_visit (graph hL) (walk_inv _ Q)
      (walk_join _ (walk_inv _ C) (walk_inv _ P)) Lv
    apply inverse_visit _ wC
    have eq : invRev w=invRev q ++ invRev [a] ++ invRev p := by
      rw [E,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
    rw [eq]
    simpa only [List.append_assoc] using H
  cases d
  · exact ⟨L',R,Ls,Rs,V2,V1⟩
  · exact ⟨R,L',Rs,Ls,V1,V2⟩

open Lean in
run_cmd do
  for d in [``first_bridge_visits,``rotates_visit,``inverse_visit,``closed_bridge_visits_both] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
