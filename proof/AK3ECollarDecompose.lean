import AK3ECollarWalk

namespace AK3.ESymbolic.Long
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

theorem bridge_motion {n L d u v w} (h : Walk (BridgeStep n L d) u w v)
    (hne : w≠[]) :
    ∃ i j, i≤n ∧ j≤n ∧ u=pos n i ∧ v=pos n j ∧
      (if d then j+w.length=i else i+w.length=j) := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | @cons u t v a w h ht ih =>
    obtain ⟨i,hi,h⟩ := h
    cases d
    · obtain ⟨rfl,et,_⟩ := h
      by_cases he : w=[]
      · subst w
        cases ht
        exact ⟨i,i+1,by omega,by omega,rfl,et,by simp⟩
      · obtain ⟨j,k,_,hk,ej,ek,eq⟩ := ih he
        have e : i+1=j := pos_inj n (et.symm.trans ej)
        exact ⟨i,k,by omega,hk,rfl,ek,by simp at eq ⊢; omega⟩
    · obtain ⟨rfl,et,_⟩ := h
      by_cases he : w=[]
      · subst w
        cases ht
        exact ⟨i+1,i,by omega,by omega,rfl,et,by simp⟩
      · obtain ⟨j,k,_,hk,ej,ek,eq⟩ := ih he
        have e : i=j := pos_inj n (et.symm.trans ej)
        exact ⟨i+1,k,by omega,hk,rfl,ek,by simp at eq ⊢; omega⟩

theorem bridge_nonempty_uniform {n L u v w}
    (h : Walk (AnyBridge n L) u w v) (hn : NoBack w) (hne : w≠[]) :
    ∃ d, Walk (BridgeStep n L d) u w v := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons a t =>
    obtain ⟨d,a⟩ := a
    exact ⟨d,bridge_uniform a t hn⟩

theorem coordinate_at_petal {n i : ℕ} {s : Fin 22} (h : i≤n)
    (e : pos n i=.inl s) : (i=0 ∧ s=0) ∨ (i=n ∧ s=9) := by
  by_cases hi : i<n
  · exact Or.inl (pos_before_inl hi e)
  · have ei : i=n := by omega
    subst i
    by_cases hn : n=0
    · exact Or.inl ⟨hn,by simpa [pos,hn,eq_comm] using e⟩
    · exact Or.inr ⟨rfl,by simpa [pos,hn,eq_comm] using e⟩

theorem bridge_no_between_petals {f n L}
    (hL : Legal f n L) (hn : 7<n) (i : Short.PetalStart) (sg : Bool)
    {p b q : Word} (eq : Short.period i sg=p++b++q)
    {s t : Fin 22} (h : Walk (AnyBridge n L) (.inl s) b (.inl t)) : b=[] := by
  by_contra hne
  have hred : NoBack b := noBack_factor p b q (eq ▸ period_noBack i sg)
  obtain ⟨d,H⟩ := bridge_nonempty_uniform h hred hne
  have hb := Short.oriented_period_factor_length_le_seven f i sg d p b q eq (bridge_letters hL H)
  obtain ⟨a,c,ha,hc,ea,ec,hes⟩ := bridge_motion H hne
  have hbl : b.length≠0 := fun e => hne (List.length_eq_zero_iff.mp e)
  rcases coordinate_at_petal ha ea.symm with h1 | h1 <;>
    rcases coordinate_at_petal hc ec.symm with h2 | h2 <;>
    cases d <;> simp at hes <;> omega

theorem split_first_petal {n L u v w} (h : Walk (Step n L) u w v) :
    Walk (AnyBridge n L) u w v ∨
    ∃ b a q s t, w=b++a::q ∧ Walk (AnyBridge n L) u b s ∧ PetalStep s a t ∧
      Walk (Step n L) t q v := by
  induction h with
  | nil => exact Or.inl (.nil _)
  | @cons u t v a w h ht ih =>
    rcases step_split h with hp | hb
    · exact Or.inr ⟨[],a,w,u,t,rfl,.nil _,hp,ht⟩
    · rcases ih with hq | ⟨b,c,q,s,r,rfl,hb',hp,ht'⟩
      · exact Or.inl (.cons hb hq)
      · exact Or.inr ⟨a::b,c,q,s,r,rfl,.cons hb hb',hp,ht'⟩

theorem from_petal {f n L}
    (hL : Legal f n L) (hn : 7<n) (i : Short.PetalStart) (sg : Bool)
    {p w : Word} {u : Fin 22} {v : V}
    (eq : Short.period i sg=p++w) (h : Walk (Step n L) (.inl u) w v) :
    ∃ a b r, w=a++b ∧ Walk PetalStep (.inl u) a (.inl r) ∧
      Walk (AnyBridge n L) (.inl r) b v := by
  induction w generalizing p u with
  | nil => exact ⟨[],[],u,rfl,.nil _,by cases h; exact .nil _⟩
  | cons c w ih =>
    cases h with
    | cons hc ht =>
      rename_i t
      rcases step_split hc with hpc | hbc
      · obtain ⟨s,r,es,rfl,e⟩ := hpc
        obtain ⟨a,b,r',hw,ha,hb⟩ := ih (p:=p++[c]) (u:=r)
          (by simpa [List.append_assoc] using eq) ht
        exact ⟨c::a,b,r',by simp [hw],.cons ⟨s,r,es,rfl,e⟩ ha,hb⟩
      · rcases split_first_petal ht with hb | ⟨b,a,q,s,r,wEq,hb,hp,_⟩
        · exact ⟨[],c::w,u,rfl,.nil _,.cons hbc hb⟩
        · obtain ⟨j,k,rfl,_,_⟩ := hp
          have H := bridge_no_between_petals hL hn i sg
            (p:=p) (b:=c::b) (q:=a::q)
            (by simp [eq,wEq,List.append_assoc])
            (Walk.cons hbc hb)
          cases H

theorem period_decompose {f n L u v} (hL : Legal f n L) (hn : 7<n)
    (i : Short.PetalStart) (sg : Bool)
    (h : Walk (Step n L) u (Short.period i sg) v) :
    ∃ a b c s t, Short.period i sg=a++b++c ∧ b≠[] ∧
      Walk (AnyBridge n L) u a (.inl s) ∧ Walk PetalStep (.inl s) b (.inl t) ∧
      Walk (AnyBridge n L) (.inl t) c v := by
  rcases split_first_petal h with hb | ⟨a,k,w,o,r,eq,ha,hk,hw⟩
  · exact False.elim (noBridgeOnlyPeriod hL i sg hb)
  · obtain ⟨s,t,rfl,rfl,e⟩ := hk
    obtain ⟨b,c,r,ew,hb,hc⟩ := from_petal hL hn i sg
      (p:=a++[k]) (by simpa [List.append_assoc] using eq) hw
    exact ⟨a,k::b,c,s,r,by simpa [ew,List.append_assoc] using eq,by simp,ha,.cons ⟨s,t,rfl,rfl,e⟩ hb,hc⟩

open Lean in
run_cmd do
  for d in [``bridge_motion,``bridge_no_between_petals,``period_decompose] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Long
