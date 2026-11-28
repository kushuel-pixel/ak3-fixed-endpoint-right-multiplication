import AK3EMixedPetal

namespace AK3.ESymbolic.Mixed
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

theorem signed_step {f n L u a v} (hL : Legal (family f) n L) (ha : a∈labels f)
    (e : Step n L u a v) : PetalStep u a v ∨ BridgeStep n L false u a v := by
  rcases step_cases e with p | b | b
  · exact Or.inl p
  · exact Or.inr b
  · obtain ⟨j,hj,_,_,rfl⟩ := b
    exact False.elim (separate_alphabet _ _ (hL.1 j hj) ((same_alphabet f _).mp ha))

theorem petal_inl {u v a} (hp : PetalStep u a v) :
    ∃ (s t : Fin 22), u=.inl s ∧ v=.inl t := by
  obtain ⟨s,t,e,e',_⟩ := hp
  exact ⟨s,t,e,e'⟩

theorem petal_walk_ends {u v w} (h : Walk PetalStep u w v) (hne : w≠[]) :
    ∃ (s t : Fin 22), u=.inl s ∧ v=.inl t := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | @cons u t v a w h ht ih =>
    obtain ⟨s,r,es,er⟩ := petal_inl h
    by_cases e : w=[]
    · subst w; cases ht; exact ⟨s,r,es,er⟩
    · obtain ⟨_,p,_,ep⟩ := ih e
      exact ⟨s,p,es,ep⟩

theorem petal_walk_eval {u v w}
    (h : Walk PetalStep u w v) {s t : Fin 22}
    (es : u=.inl s) (et : v=.inl t) : petalGraph.walk s w=some t := by
  induction h generalizing s t with
  | nil =>
    obtain rfl := Sum.inl.inj (es.symm.trans et)
    rfl
  | cons hp ht ih =>
    obtain ⟨p,q,ep,eq,e⟩ := hp
    have er : p=s := Sum.inl.inj (ep.symm.trans es)
    subst s
    simpa [Graph.walk,petalGraph,e] using ih eq et

theorem signed_from_right {f n L u v w}
    (hL : Legal (family f) n L) (h : Walk (Step n L) u w v) (hs : Signed f w)
    {p : Fin 22} (E : u=.inl p) (side : pside p=true) : Walk PetalStep u w v := by
  induction h generalizing p with
  | nil => exact .nil _
  | cons he ht ih =>
    rcases signed_step hL (hs _ List.mem_cons_self) he with hp | hb
    · obtain ⟨a,b,ea,eb⟩ := petal_inl hp
      have eq : p=a := Sum.inl.inj (E.symm.trans ea)
      have e := petal_walk_side (Walk.cons hp (.nil _)) p b E eb
      exact .cons hp (ih (fun w hw => hs w (.tail _ hw)) eb (e.symm.trans side))
    · obtain ⟨j,hj,eq,_,_⟩ := hb
      obtain ⟨_,rfl⟩ := pos_before_inl hj (eq.symm.trans E)
      cases side

theorem signed_after_entry {f n L u v w} (hL : Legal (family f) n L)
    (h : Walk (Step n L) u w v) (hs : Signed f w)
    {k : Nat} (hk : 0 < k) (hkn : k ≤ n) (ek : u=pos n k) :
    ∃ b q j, w=b++q ∧ j≤n ∧
      Walk (BridgeStep n L false) u b (pos n j) ∧ Walk PetalStep (pos n j) q v := by
  induction h generalizing k with
  | nil => exact ⟨[],[],k,rfl,hkn,by rw [←ek]; exact .nil _,by rw [←ek]; exact .nil _⟩
  | @cons u t v a w h ht ih =>
    rcases signed_step hL (hs _ List.mem_cons_self) h with hp | hb
    · obtain ⟨s,p,es,ep⟩ := petal_inl hp
      rcases coordinate_at_petal hkn (ek.symm.trans es) with h0 | ⟨rfl,rfl⟩
      · omega
      · have pp := petal_walk_side (Walk.cons hp (.nil _)) 9 p es ep
        have tail := signed_from_right hL ht (fun a ha => hs a (.tail _ ha)) ep pp.symm
        exact ⟨[],a::w,k,rfl,le_rfl,by rw [←ek]; exact .nil _,by rw [←ek]; exact .cons hp tail⟩
    · obtain ⟨j,hj,ej,et,e⟩ := hb
      obtain ⟨b,q,k',eq,hk',wb,wp⟩ := ih (fun a ha => hs a (.tail _ ha))
        (k:=j+1) (by omega) (by omega) et
      exact ⟨a::b,q,k',by simp [eq],hk',.cons ⟨j,hj,ej,et,e⟩ wb,wp⟩

theorem signed_decompose {f n L u v w} (hL : Legal (family f) n L)
    (h : Walk (Step n L) u w v) (hs : Signed f w) :
    Walk PetalStep u w v ∨
    ∃ p b q i j, w=p++b++q ∧ b≠[] ∧ i≤n ∧ j≤n ∧
      Walk PetalStep u p (pos n i) ∧
      Walk (BridgeStep n L false) (pos n i) b (pos n j) ∧
      Walk PetalStep (pos n j) q v := by
  induction h with
  | nil => exact Or.inl (.nil _)
  | cons h ht ih =>
    have htail := fun a ha => hs a (.tail _ ha)
    rcases signed_step hL (hs _ List.mem_cons_self) h with hp | hb
    · rcases ih htail with h | ⟨p,b,q,i,j,eq,hnb,hi,hj,hp',hb,hq⟩
      · exact Or.inl (.cons hp h)
      · exact Or.inr ⟨_::p,b,q,i,j,by simp [eq],hnb,hi,hj,.cons hp hp',hb,hq⟩
    · obtain ⟨i,hi,ei,et,e⟩ := hb
      obtain ⟨b,q,j,eq,hj,hb,hq⟩ := signed_after_entry hL ht htail
        (k:=i+1) (by omega) (by omega) et
      rw [ei] at *
      exact Or.inr ⟨[],_::b,q,i,j,by simp [eq],by simp,by omega,hj,.nil _,.cons ⟨i,hi,rfl,et,e⟩ hb,hq⟩

open Lean in
run_cmd do
  for d in [``signed_step,``petal_walk_eval,``signed_from_right,``signed_decompose] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Mixed
