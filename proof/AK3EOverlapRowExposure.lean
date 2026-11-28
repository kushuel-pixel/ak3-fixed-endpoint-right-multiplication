import AK3EOverlapTrackCrossing

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long
open AK3.EUniqueBridge
open FreeGroup (invRev)

theorem track_to_walk {f n L u v w} (hL : Legal f n L)
    (P : Walk (Step n L) u w v) : (graph hL).walk u w=some v := by
  have z := walk_map (graph hL) id (fun E => (chooseEdge_iff hL).mpr E) P
  exact z

theorem track_inverse {R S : V→Letter→V→Prop} {u v w}
    (inv : ∀ a b l, R a l b → S b (flip l) a)
    (H : Walk R u w v) : Walk S v (invRev w) u := by
  induction H with
  | nil => exact .nil _
  | cons A _ ih =>
    rw [FreeGroup.invRev_cons,inv_single]
    exact ih.append (.cons (inv _ _ _ A) (.nil _))

theorem step_bridge_inverse {n L d u v a} (H : BridgeStep n L d u a v) :
    BridgeStep n L (!d) v (flip a) u := by
  cases d
  · obtain ⟨i,hi,rfl,rfl,rfl⟩ := H
    exact ⟨i,hi,rfl,rfl,rfl⟩
  · obtain ⟨i,hi,rfl,rfl,rfl⟩ := H
    exact ⟨i,hi,rfl,rfl,AK3.Terminal.SPSM.E3Graph.flip_flip _⟩

theorem exact_track_word {f z d b}
    (B : Walk (BridgeStep z.length (Mixed.tape f z) d)
      (departAt z.length d) b (arriveAt z.length d)) :
    b=(if d then invRev z else z) := by
  cases d
  · have len := motion_coords B rfl rfl
    have hlen : b.length=z.length := by simpa [departAt,arriveAt] using len
    have eq := Mixed.trace_is_slice B (i:=0) rfl
    simpa [hlen] using eq
  · have R := track_inverse (R:=BridgeStep z.length (Mixed.tape f z) true)
      (S:=BridgeStep z.length (Mixed.tape f z) false)
      (fun _ _ _ h => step_bridge_inverse (d:=true) h) B
    have len := motion_coords R rfl rfl
    have hlen : (invRev b).length=z.length := by
      simpa [departAt,arriveAt,FreeGroup.invRev_length] using len
    have eq := Mixed.trace_is_slice R (i:=0) rfl
    rw [List.drop_zero,hlen,List.take_length] at eq
    simpa only [FreeGroup.invRev_invRev, Bool.true_eq, ite_true] using congrArg invRev eq

theorem expose_between_visits {n L p w q start end' s t} (hn : 0<n)
    (P : Walk (Step n L) start p (.inl s)) (W : Walk (Step n L) (.inl s) w (.inl t))
    (Q : Walk (Step n L) (.inl t) q end') (red : NoBack (p++w++q))
    (different : pside s≠pside t) (outside : ¬OnSide (!pside s) end') :
    ∃ pre b sg post, p++w++q=pre++b++Short.period (arrival (pside s)) sg++post ∧
      Walk (BridgeStep n L (pside s)) (departAt n (pside s)) b (arriveAt n (pside s)) := by
  have middle := trace_opposite_petals hn W (noBack_factor p w q red) rfl rfl different
  obtain ⟨a,b,c,E,hnB,A,B,C⟩ := middle
  have full : TrackCross n L (pside s) start end' (p++w++q) :=
    ⟨p++a,b,c++q,by simp only [E,List.append_assoc],hnB,P.append A,B,C.append Q⟩
  exact expose_track_crossing hn full red outside

theorem expose_mixed_cycle_from_petal {f z p q r s} {hL : Legal (Mixed.family f) z.length (Mixed.tape f z)}
    (hn : 0 < z.length)
    (P : (graph hL).walk (.inl r) p=some (.inl s))
    (Q : (graph hL).walk (.inl s) q=some (.inl r)) (red : NoBack (p++q))
    (different : pside r≠pside s) :
    ∃ pre sg post, p++q=pre++(if pside r then invRev z else z)++
        Short.period (arrival (pside r)) sg++post := by
  have outside : ¬ OnSide (!pside r) (.inl r) := by
    rintro ⟨t,eq,sg⟩
    have rEq := Sum.inl.inj eq
    subst t
    generalize z : pside r=d at sg
    cases d <;> cases sg
  have H := expose_between_visits hn (.nil (.inl r)) (asWalk hL P) (asWalk hL Q)
    (by simpa only [List.nil_append] using red) different outside
  obtain ⟨pre,b,sg,post,eq,B⟩ := H
  exact ⟨pre,sg,post,by simpa only [List.nil_append,exact_track_word B] using eq⟩

theorem exact_petal_based_residual {f z p q overlap a l r u v b e}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (neq : l≠r)
    (left : (graph (Mixed.tape_legal hs hl hr)).walk l overlap=some u)
    (right : (graph (Mixed.tape_legal hs hl hr)).walk r overlap=some v)
    (P : (graph (Mixed.tape_legal hs hl hr)).walk (.inl b) p=some (.inl e))
    (Q : (graph (Mixed.tape_legal hs hl hr)).walk (.inl e) q=some (.inl b))
    (E : overlap++a=p++q) (red : NoBack (p++q)) (different : pside b≠pside e) :
    ∃ sg, Factor (Short.period (arrival (pside b)) sg) a ∧ Opposed a := by
  obtain ⟨pre,sg,post,Z⟩ := expose_mixed_cycle_from_petal (List.length_pos_of_mem hm) P Q red different
  have U := Mixed.mixed_bridge_unique hs hm hl hr
  have unique : UniqueStart (graph (Mixed.tape_legal hs hl hr)) (if pside b then invRev z else z) := by
    cases pside b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact U.1
    · exact U.2
  obtain ⟨_,fact,opp⟩ := exposed_petal_residual unique neq left right _ sg (E.trans Z)
  exact ⟨sg,fact,opp⟩

open Lean in
run_cmd do
  for d in [``track_inverse,``exact_track_word,``expose_between_visits,``expose_mixed_cycle_from_petal,
      ``exact_petal_based_residual] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
