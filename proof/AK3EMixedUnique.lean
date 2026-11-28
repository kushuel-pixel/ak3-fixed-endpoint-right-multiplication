import AK3EMixedTape

namespace AK3.ESymbolic.Mixed
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

theorem empty_walk_eq {R u v} (h : Walk R u [] v) : u=v := by cases h; rfl

theorem mixed_bridge_ends {f w} (hs : Signed f w) (hm : other f∈w)
    (hl : w.head?=some (main f)) (hr : w.getLast?=some (main f)) (u v : V) :
    (graph (tape_legal hs hl hr)).walk u w=some v ↔ u=.inl 0 ∧ v=.inl 9 := by
  have hn : 0 < w.length := List.length_pos_of_mem hm
  let hL := tape_legal hs hl hr
  constructor
  · intro e
    have H := asWalk hL e
    rcases signed_decompose hL H hs with P | ⟨p,b,q,i,j,E,hnb,hi,hj,P,B,Q⟩
    · have hne : w≠[] := by intro h; cases h; simp at hm
      obtain ⟨s,t,es,et⟩ := petal_walk_ends P hne
      exact False.elim (pure_signed_true_word
        (petal_pure hs (petal_walk_eval P es et) (.inl ⟨hl,hr⟩)) hm)
    · have move : i+b.length=j := motion_coords B rfl rfl
      have pb : 0 < b.length := by
        have hzero : b.length ≠ 0 := fun a => hnb (List.length_eq_zero_iff.mp a)
        omega
      have len : w.length=p.length+b.length+q.length := by rw [E,List.length_append,List.length_append]
      have allP : Signed f p := fun a ha => hs a (E ▸ List.mem_append_left q (List.mem_append_left b ha))
      have allQ : Signed f q := fun a ha => hs a (E ▸ List.mem_append_right (p++b) ha)
      have SL := trace_is_slice B rfl
      by_cases ep : p=[]
      · have eu := empty_walk_eq (ep ▸ P)
        by_cases eq : q=[]
        · have ev := empty_walk_eq (eq ▸ Q)
          have i0 : i=0 := by simp [ep,eq] at len; omega
          have jn : j=w.length := by simp [ep,eq] at len; omega
          rw [eu,←ev,i0,jn]
          simp [pos,show w.length≠0 by omega]
        · obtain ⟨jn,t,_,hq⟩ := suffix_is_collar hj Q eq (by omega)
          have iq : i=q.length := by simp [ep] at len; omega
          have bd : (w.drop i).length≤b.length := by rw [List.length_drop]; omega
          have E' : w=b++q := by simpa [ep] using E
          rw [List.take_of_length_le bd,iq] at SL
          exact False.elim (pure_signed_true_word
            (pure_suffix_shift E' SL eq (petal_pure allQ hq (.inr (.inr rfl)))) hm)
      · obtain ⟨i0,s,_,hp⟩ := prefix_is_collar P ep (by omega)
        by_cases eq : q=[]
        · have E' : w=p++b := by simpa [eq] using E
          rw [i0,List.drop_zero] at SL
          exact False.elim (pure_signed_true_word
            (pure_prefix_shift E' SL ep (petal_pure allP hp (.inr (.inl rfl)))) hm)
        · obtain ⟨jn,_,_,_⟩ := suffix_is_collar hj Q eq (by omega)
          have pp : p.length≠0 := fun a => ep (List.length_eq_zero_iff.mp a)
          omega
  · rintro ⟨rfl,rfl⟩
    have HH := trace_full_bridge hL (i:=0) (by omega)
    simpa [pos,show w.length≠0 by omega] using HH

theorem inverse_mixed_bridge_ends {f w} (hs : Signed f w) (hm : other f∈w)
    (hl : w.head?=some (main f)) (hr : w.getLast?=some (main f)) (u v : V) :
    (graph (tape_legal hs hl hr)).walk u (FreeGroup.invRev w)=some v ↔ u=.inl 9 ∧ v=.inl 0 := by
  constructor
  · intro h
    have H := walk_inv (graph (tape_legal hs hl hr)) h
    rw [FreeGroup.invRev_invRev] at H
    exact ((mixed_bridge_ends hs hm hl hr v u).mp H).symm
  · rintro ⟨rfl,rfl⟩
    exact walk_inv _ ((mixed_bridge_ends hs hm hl hr _ _).mpr ⟨rfl,rfl⟩)

theorem mixed_bridge_unique {f w} (hs : Signed f w) (hm : other f∈w)
    (hl : w.head?=some (main f)) (hr : w.getLast?=some (main f)) :
    AK3.EUniqueBridge.UniqueStart (graph (tape_legal hs hl hr)) w ∧
    AK3.EUniqueBridge.UniqueStart (graph (tape_legal hs hl hr)) (FreeGroup.invRev w) := by
  have H : AK3.EUniqueBridge.UniqueStart (graph (tape_legal hs hl hr)) w := by
    refine ⟨.inl 0,⟨.inl 9,(mixed_bridge_ends hs hm hl hr _ _).mpr ⟨rfl,rfl⟩⟩,?_⟩
    rintro u ⟨v,h⟩
    exact ((mixed_bridge_ends hs hm hl hr u v).mp h).1
  exact ⟨H,AK3.EUniqueBridge.unique_inv _ H⟩

open Lean in
run_cmd do
  for d in [``mixed_bridge_ends,``inverse_mixed_bridge_ends,``mixed_bridge_unique] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Mixed
