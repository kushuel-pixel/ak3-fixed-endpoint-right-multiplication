import AK3EOverlapPetalOrbit

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long

def arrival (d : Bool) : Fin 22 := if d then 0 else 9

def OnSide (d : Bool) (v : V) : Prop :=
  ∃ i, v=.inl i ∧ pside i=d

theorem side_arrival (d : Bool) : pside (arrival d)= !d := by cases d <;> rfl

theorem anchor_interior_step {n L d w p b} (h : p≠arrival d)
    (side : pside p=pside (arrival d)) (E : Step n L (.inl p) b w) :
    ∃ j : Fin 22, w=.inl j ∧ petal p b=some j := by
  rcases step_cases E with ⟨s,j,ee,ej,e⟩ | ⟨i,hi,ee,_,_⟩ | ⟨i,hi,ee,_,_⟩
  · obtain rfl := Sum.inl.inj ee
    exact ⟨j,ej,e⟩
  · obtain ⟨_,rfl⟩ := pos_before_inl hi ee.symm
    cases d
    · cases side
    · exact False.elim (h rfl)
  · obtain ⟨_,rfl⟩ := pos_after_inl hi ee.symm
    cases d
    · exact False.elim (h rfl)
    · cases side

theorem no_continued_bridge_at_arrival {n L d v b}
    (H : BridgeStep n L d (.inl (arrival d)) b v) : False := by
  cases d
  · obtain ⟨i,hi,e,_,_⟩ := H
    have c := (pos_before_inl hi e.symm).2
    exact (by decide : (9 : Fin 22)≠0) c
  · obtain ⟨i,hi,e,_,_⟩ := H
    have c := (pos_after_inl hi e.symm).2
    exact (by decide : (0 : Fin 22)≠9) c

/-- After arriving via a bridge edge, a reduced continuation either makes
the complete first petal orbit, or has not yet left that petal. -/
theorem bridge_arrival_orbit {n L d u v prev w}
    (A : BridgeStep n L d u prev (.inl (arrival d)))
    (T : Walk (Step n L) (.inl (arrival d)) w v) (red : NoBack (prev::w)) :
    (∃ sg rest, w=Short.period (arrival d) sg++rest ∧
      Walk (Step n L) (.inl (arrival d)) rest v) ∨ OnSide (!d) v := by
  cases w with
  | nil =>
    have h : (Sum.inl (arrival d) : V)=v := by cases T; rfl
    exact Or.inr ⟨arrival d,h.symm,side_arrival d⟩
  | cons b w =>
    cases T with
    | cons E W =>
      rcases step_split E with P | ⟨d',B⟩
      · obtain ⟨s,j,es,ej,F⟩ := P
        obtain rfl := Sum.inl.inj es
        have z := after_first_petal (fun p b q h H W => anchor_interior_step h H W)
          F (by rw [←ej]; exact W) (noBack_tail red)
        rcases z with H | ⟨i,ei,_,si⟩
        · exact Or.inl H
        · exact Or.inr ⟨i,ei,si.trans (side_arrival _)⟩
      · have de := adjacent_bridge A B (noBack_pair red)
        subst d'
        exact False.elim (no_continued_bridge_at_arrival B)

theorem bridge_arrival_exposes {n L d u v prev w}
    (A : BridgeStep n L d u prev (.inl (arrival d)))
    (T : Walk (Step n L) (.inl (arrival d)) w v) (red : NoBack (prev::w))
    (outside : ¬ OnSide (!d) v) :
    ∃ sg rest, w=Short.period (arrival d) sg++rest ∧
      Walk (Step n L) (.inl (arrival d)) rest v :=
  (bridge_arrival_orbit A T red).resolve_right outside

open Lean in
run_cmd do
  for d in [``anchor_interior_step,``bridge_arrival_orbit,``bridge_arrival_exposes] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
