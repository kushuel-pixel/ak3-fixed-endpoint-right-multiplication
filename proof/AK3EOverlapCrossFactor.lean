import AK3EMixedTape

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

def CompleteFactor (n : Nat) (L : Nat → Letter) (w : Word) : Prop :=
  ∃ p b q, w=p++b++q ∧ Walk (BridgeStep n L false) (pos n 0) b (pos n n)

theorem full_forward_from_left {n L u w} (_hn : 0 < n)
    (A : Walk (BridgeStep n L false) (pos n 0) w u) (hne : w≠[])
    {s : Fin 22} (es : u=.inl s) :
    Walk (BridgeStep n L false) (pos n 0) w (pos n n) := by
  obtain ⟨i,j,_,hj,ei,ej,H⟩ := bridge_motion A hne
  have i0 : i=0 := (pos_inj n ei).symm
  have hw : 0 < w.length := List.length_pos_iff.mpr hne
  have move : i+w.length=j := H
  rcases coordinate_at_petal hj (ej.symm.trans es) with e | e
  · omega
  · rwa [ej, e.1] at A

theorem leaves_left_to_right {n L u v w}
    (hn : 0 < n)
    (H : Walk (Step n L) u w v) (red : NoBack w)
    {s t : Fin 22} (eu : u=.inl s) (ev : v=.inl t)
    (ls : pside s=false) (rs : pside t=true) : CompleteFactor n L w := by
  induction H generalizing s t with
  | nil =>
    have e := Sum.inl.inj (eu.symm.trans ev)
    cases e
    rw [ls] at rs
    cases rs
  | @cons u z v a w e h ih =>
    rcases step_split e with P | ⟨d,B⟩
    · obtain ⟨i,j,ei,ej,k⟩ := P
      have se : i=s := Sum.inl.inj (ei.symm.trans eu)
      have t' := petal_side_check i a j k
      have Lj : pside j=false := t'.symm.trans (se ▸ ls)
      obtain ⟨p,b,q,E,F⟩ := ih (noBack_tail red) ej ev Lj rs
      exact ⟨a::p,b,q,by simp [E],F⟩
    · have D : d=false := by
        cases d
        · rfl
        · obtain ⟨i,hi,ei,_,_⟩ := B
          have es := (pos_after_inl hi (ei.symm.trans eu)).2
          cases es
          cases ls
      subst d
      have eu0 : u=pos n 0 := by
        obtain ⟨i,hi,ei,_,_⟩ := B
        have h0 := (pos_before_inl hi (ei.symm.trans eu)).1
        simpa only [h0] using ei
      rcases split_first_petal h with Q | ⟨b,c,q,r,r',E,P,PE,_⟩
      · have F := bridge_uniform B Q red
        rw [eu0] at F
        exact ⟨[],a::w,[],by simp,full_forward_from_left hn F (by simp) ev⟩
      · obtain ⟨j,k,ej,_,_⟩ := PE
        have rd : NoBack (a::b) := by
          have rr : NoBack ((a::b)++c::q) := by simpa only [E,List.cons_append] using red
          exact List.IsChain.prefix rr (List.prefix_append _ _)
        have F := bridge_uniform B P rd
        rw [eu0] at F
        exact ⟨[],a::b,c::q,by simp [E],full_forward_from_left hn F (by simp) ej⟩

theorem mixed_complete_factor_eq {f z w} (C : CompleteFactor z.length (Mixed.tape f z) w) :
    ∃ p q, w=p++z++q := by
  obtain ⟨p,b,q,E,B⟩ := C
  have length : b.length=z.length := by
    have L := motion_coords B rfl rfl
    simpa using L
  have eq := Mixed.trace_is_slice B rfl
  rw [List.drop_zero,length,List.take_length] at eq
  exact ⟨p,q,by simpa only [eq] using E⟩

open Lean in
run_cmd do
  for d in [``full_forward_from_left,``leaves_left_to_right,``mixed_complete_factor_eq] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
