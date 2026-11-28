import AK3EOverlapCyclicVisits

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long
open AK3.EUniqueBridge
open FreeGroup (invRev IsReduced IsCyclicallyReduced isReduced_cons_cons)

theorem good_letters_no_cancel {a b : Letter} (good : a.1=b.1 → a.2=b.2) : b≠flip a := by
  rintro rfl
  have no : ∀ d : Bool, d≠ !d := by decide +kernel
  exact no a.2 (good rfl)

theorem noBack_of_reduced {w : Word} (H : IsReduced w) : NoBack w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      obtain ⟨g,h⟩ := isReduced_cons_cons.mp H
      exact List.isChain_cons_cons.mpr ⟨good_letters_no_cancel g,ih h⟩

theorem cyclic_noBack {w : Word} (H : IsCyclicallyReduced w) : CyclicNoBack w := by
  intro p q E
  have R := noBack_of_reduced H.1
  have D : NoBack (w++w) :=
    List.isChain_append.mpr ⟨R,R,fun a h b k => good_letters_no_cancel (H.2 a h b k)⟩
  apply noBack_factor p (q++p) q
  simpa only [E,List.append_assoc] using D

theorem step_track_split {n L u w v} (H : Walk (Step n L) u w v) :
    Walk PetalStep u w v ∨ (∃ p a q s t d, w=p++[a]++q ∧
      Walk (Step n L) u p s ∧ BridgeStep n L d s a t ∧ Walk (Step n L) t q v) := by
  induction H with
  | nil => exact Or.inl (.nil _)
  | @cons u t v a w A B ih =>
    rcases step_split A with Ap | ⟨d,Ab⟩
    · rcases ih with P | ⟨p,b,q,s,t,d,eq,P,E,Q⟩
      · exact Or.inl (.cons Ap P)
      · exact Or.inr ⟨a::p,b,q,s,t,d,by simp [eq],.cons A P,E,Q⟩
    · exact Or.inr ⟨[],a,w,u,t,d,rfl,.nil _,Ab,B⟩

theorem exposed_from_ordered_visits {f n L u w s t}
    (hL : Legal f n L) (hn : 0<n) (C : (graph hL).walk u w=some u)
    (R : NoBack w)
    (order : ∃ p q, w=p++q ∧ (graph hL).walk u p=some (.inl s) ∧
      ∃ a b, q=a++b ∧ (graph hL).walk (.inl s) a=some (.inl t))
    (D : pside s≠pside t) (out : ¬OnSide (!pside s) u) :
    ∃ pre b sg post, w=pre++b++Short.period (arrival (pside s)) sg++post ∧
      Walk (BridgeStep n L (pside s)) (departAt n (pside s)) b (arriveAt n (pside s)) := by
  obtain ⟨p,q,H,P,a,k,E,M⟩ := order
  have V : (graph hL).walk (.inl t) k=some u := by
    rw [H,E,walk_append,P] at C
    change (graph hL).walk (.inl s) (a++k)=some u at C
    rw [walk_append,M] at C
    exact C
  have E' : w=p++a++k := by simp only [H,E,List.append_assoc]
  obtain ⟨pre,b,sg,post,J,B⟩ := expose_between_visits hn (asWalk hL P) (asWalk hL M)
    (asWalk hL V) (E' ▸ R) D out
  exact ⟨pre,b,sg,post,E'.trans J,B⟩

theorem ordered_visits {Z : Type} (G : Graph Z) {u s t : Z} {w : Word}
    (VS : Visits G u w s) (VT : Visits G u w t) :
    (∃ p q, w=p++q ∧ G.walk u p=some s ∧ ∃ a b, q=a++b ∧ G.walk s a=some t) ∨
    (∃ p q, w=p++q ∧ G.walk u p=some t ∧ ∃ a b, q=a++b ∧ G.walk t a=some s) := by
  have one : ∀ (s t : Z) (p q l r : Word), w=p++q → w=l++r →
      G.walk u p=some s → G.walk u l=some t → p.length≤l.length →
      (∃ p q, w=p++q ∧ G.walk u p=some s ∧ ∃ a b, q=a++b ∧ G.walk s a=some t) := by
    intro s t p q l r e e' P L len
    obtain ⟨a,ha⟩ := List.prefix_of_prefix_length_le
      (show p <+: w from ⟨q,e.symm⟩) (show l <+: w from ⟨r,e'.symm⟩) len
    have E : q=a++r := List.append_cancel_left (by simpa only [←ha,List.append_assoc] using e.symm.trans e')
    rw [←ha,walk_append,P] at L
    exact ⟨p,q,e,P,a,r,E,L⟩
  obtain ⟨p,q,e,P⟩ := VS
  obtain ⟨l,r,e',L⟩ := VT
  by_cases len : p.length≤l.length
  · exact Or.inl (one s t p q l r e e' P L len)
  · exact Or.inr (one t s l r p q e' e L P (by omega))

theorem opposite_visits_expose {f z u w} {hL : Legal (Mixed.family f) z.length (Mixed.tape f z)}
    (hn : 0 < z.length) (C : (graph hL).walk u w=some u) (red : NoBack w)
    {l r} (L : OnSide false l) (R : OnSide true r)
    (LV : Visits (graph hL) u w l) (RV : Visits (graph hL) u w r) :
    ∃ d pre sg post, w=pre++(if d then invRev z else z)++Short.period (arrival d) sg++post := by
  obtain ⟨s,rfl,ss⟩ := L
  obtain ⟨t,rfl,ts⟩ := R
  have ex : ∀ {l r : Fin 22}, pside l≠pside r →
      (∃ p q, w=p++q ∧ (graph hL).walk u p=some (.inl l) ∧
        ∃ a b, q=a++b ∧ (graph hL).walk (.inl l) a=some (.inl r)) →
      (¬OnSide (!pside l) u) →
      ∃ d pre sg post, w=pre++(if d then invRev z else z)++Short.period (arrival d) sg++post := by
    intro l r diff O out
    have K := exposed_from_ordered_visits hL hn C red O diff out
    obtain ⟨pre,b,sg,post,E,B⟩ := K
    exact ⟨pside l,pre,sg,post,by simpa only [exact_track_word B] using E⟩
  cases u with
  | inr k =>
    rcases ordered_visits _ LV RV with O | O
    · exact ex (by simp [ss,ts]) O (by rintro ⟨a,e,_⟩; cases e)
    · exact ex (by simp [ss,ts]) O (by rintro ⟨a,e,_⟩; cases e)
  | inl k =>
    cases sk : pside k
    · obtain ⟨a,b,E,P⟩ := RV
      have fit := expose_mixed_cycle_from_petal hn P
        (by rw [E,walk_append,P] at C; exact C) (E ▸ red) (by simp [sk,ts])
      obtain ⟨pre,sg,post,H⟩ := fit
      exact ⟨pside k,pre,sg,post,E.trans H⟩
    · obtain ⟨a,b,E,P⟩ := LV
      have fit := expose_mixed_cycle_from_petal hn P
        (by rw [E,walk_append,P] at C; exact C) (E ▸ red) (by simp [sk,ss])
      obtain ⟨pre,sg,post,H⟩ := fit
      exact ⟨pside k,pre,sg,post,E.trans H⟩

theorem cyclic_row_spelling {f z u w} {hL : Legal (Mixed.family f) z.length (Mixed.tape f z)}
    (hn : 0 < z.length) (C : (graph hL).walk u w=some u)
    (red : IsCyclicallyReduced w) (hne : w≠[]) :
    (¬HasBridge hL u w ∧ ∃ i sg rest, w=Short.period i sg++rest) ∨
    (HasBridge hL u w ∧ ∃ d pre sg post,
      w=pre++(if d then invRev z else z)++Short.period (arrival d) sg++post) := by
  rcases step_track_split (asWalk hL C) with P | ⟨p,a,q,s,t,d,E,P,B,Q⟩
  · have no : ¬HasBridge hL u w := by
      rintro ⟨p,a,q,s,t,d,E,S,B,T⟩
      rw [E,List.append_assoc] at P
      obtain ⟨s',P1,R⟩ := split_track (p:=p) P
      have is : s'=s := Option.some.inj ((walk_map (graph hL) id
        (fun v => by obtain ⟨i,j,rfl,rfl,e⟩ := v; exact (chooseEdge_iff hL).mpr (.petal e)) P1).symm.trans S)
      subst s'
      cases R with
      | cons first rest =>
        obtain ⟨i,j,rfl,rfl,e⟩ := first
        cases d
        · obtain ⟨idx,hi,ei,et,rfl⟩ := B
          obtain ⟨rfl,rfl⟩ := pos_before_inl hi ei.symm
          have miss := attachment_labels (Mixed.family f) _ (hL.1 0 hi)
            (fun f0 => (hL.2.1 f0).1) (fun f1 => (hL.2.2 f1).1)
          rw [miss.1] at e
          cases e
        · obtain ⟨idx,hi,ei,et,rfl⟩ := B
          obtain ⟨idx',rfl⟩ := pos_after_inl hi ei.symm
          rw [idx'] at e
          have miss := attachment_labels (Mixed.family f) _ (hL.1 (z.length-1) (by omega))
            (fun f0 => (hL.2.1 f0).2) (fun f1 => (hL.2.2 f1).2)
          rw [miss.2] at e
          cases e
    obtain ⟨i,_,ei,_⟩ := Mixed.petal_walk_ends P hne
    subst u
    obtain ⟨sg,rest,e,_⟩ := closed_petal_period P hne (noBack_of_reduced red.1)
    exact Or.inl ⟨no,i,sg,rest,e⟩
  · have hb : HasBridge hL u w := ⟨p,a,q,s,t,d,E,track_to_walk hL P,B,track_to_walk hL Q⟩
    obtain ⟨l,r,L,R,LV,RV⟩ := closed_bridge_visits_both hL (cyclic_noBack red) hb
    exact Or.inr ⟨hb,opposite_visits_expose hn C (noBack_of_reduced red.1) L R LV RV⟩

open Lean in
run_cmd do
  for d in [``cyclic_noBack,``ordered_visits,``opposite_visits_expose,``cyclic_row_spelling] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
