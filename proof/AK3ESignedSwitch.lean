import AK3ECollarEmbed

namespace AK3.ESymbolic.Switch
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge.Fixture (x X y Y)
open Long

def sign (a : Letter) : Bool := decide (a=x ∨ a=Y)
def entry (d : Bool) : Fin 22 := if d then 9 else 0
def cut (d : Bool) : Fin 22 := if d then 16 else 4

theorem flip_sign : ∀ a, sign (flip a)= !(sign a) := by decide +kernel
theorem signed_pair : ∀ (a : Letter), (sign a=true ↔ a=x ∨ a=Y) ∧
    (sign a=false ↔ a=X ∨ a=y) := by decide +kernel
theorem bridge_sign : ∀ (a : Letter), a∈Short.alphabet 2 → sign a=true := by decide +kernel

theorem entry_exit : ∀ d a v, petal (entry d) a=some v → sign a=d := by decide +kernel

theorem petal_arrival : ∀ (d : Bool) s t a, pside s=d → sign a=d → petal s a=some t →
    pside t=d ∧ t≠entry d := by decide +kernel

theorem petal_switch : ∀ (d : Bool) s t (a b : Letter), pside s=d → sign a=d → petal s a=some t →
    b≠flip a → sign b≠d → (petal t b).isSome=true → t=cut d := by decide +kernel

def Bridge (n : Nat) (L : Nat→Letter) (d : Bool) (u : V) (a : Letter) (v : V) : Prop :=
  BridgeStep n L (!d) u a v

def After (n : Nat) (L : Nat→Letter) (d : Bool) (a : Letter) (v : V) : Prop :=
  (∃ u, Bridge n L d u a v) ∨
  (∃ s t, v=.inl t ∧ pside s=d ∧ sign a=d ∧ petal s a=some t)

theorem direction_of_bridge {n L d u v a} (hL : Legal 2 n L)
    (h : Bridge n L d u a v) : sign a=d := by
  cases d
  · obtain ⟨i,hi,_,_,rfl⟩ := h
    rw [flip_sign,bridge_sign _ (hL.1 i hi)]
    rfl
  · obtain ⟨i,hi,_,_,rfl⟩ := h
    exact bridge_sign _ (hL.1 i hi)

theorem bridge_other_direction {n L d u a v} (h : Bridge n L d u a v) :
    Bridge n L (!d) v (flip a) u := by
  cases d
  · obtain ⟨i,hi,rfl,rfl,rfl⟩ := h
    exact ⟨i,hi,rfl,rfl,AK3.Terminal.SPSM.E3Graph.flip_flip _⟩
  · obtain ⟨i,hi,rfl,rfl,rfl⟩ := h
    exact ⟨i,hi,rfl,rfl,rfl⟩

theorem after_petal_edge {n L d a v w b}
    (A : After n L d a v) (P : PetalStep v b w) (ne : b≠flip a) :
    (sign b=d ∧ After n L d b w) ∨ v=.inl (cut d) := by
  obtain ⟨p,q,ep,eq,E⟩ := P
  rcases A with ⟨u,h⟩ | ⟨s,t,et,hd,ha,hs⟩
  · have pEq : p=entry d := by
      cases d
      · obtain ⟨j,hj,_,ej,_⟩ := h
        exact (pos_before_inl hj (ej.symm.trans ep)).2
      · obtain ⟨j,hj,_,ej,_⟩ := h
        exact (pos_after_inl hj (ej.symm.trans ep)).2
    have hsg : sign b=d := entry_exit d b q (pEq ▸ E)
    exact Or.inl ⟨hsg,Or.inr ⟨p,q,eq,by rw [pEq]; cases d <;> rfl,hsg,E⟩⟩
  · have pt : p=t := Sum.inl.inj (ep.symm.trans et)
    subst p
    by_cases hsg : sign b=d
    · exact Or.inl ⟨hsg,Or.inr ⟨t,q,eq,(petal_arrival d s t a hd ha hs).1,hsg,E⟩⟩
    · have e := petal_switch d s t a b hd ha hs ne hsg (by simp [E])
      exact Or.inr (et.trans (congrArg Sum.inl e))

theorem after_bridge_edge {n L d e a v w b} (hL : Legal 2 n L)
    (A : After n L d a v) (B : Bridge n L e v b w) (ne : b≠flip a) :
    sign b=d ∧ After n L d b w := by
  have same : e=d := by
    rcases A with ⟨u,H⟩ | ⟨s,t,et,hd,ha,hs⟩
    · have z := adjacent_bridge H B ne
      cases e <;> cases d <;> simp_all
    · have z := petal_arrival d s t a hd ha hs
      cases e <;> cases d
      · rfl
      · obtain ⟨j,hj,ej,_,_⟩ := B
        exact False.elim (z.2 (pos_after_inl hj (ej.symm.trans et)).2)
      · obtain ⟨j,hj,ej,_,_⟩ := B
        exact False.elim (z.2 (pos_before_inl hj (ej.symm.trans et)).2)
      · rfl
  subst e
  exact ⟨direction_of_bridge hL B,Or.inl ⟨v,B⟩⟩

theorem first_switch {n L d a b v w} (hL : Legal 2 n L)
    (A : After n L d a v) (E : Step n L v b w) (ne : b≠flip a) :
    (sign b=d ∧ After n L d b w) ∨ v=.inl (cut d) := by
  rcases step_split E with P | ⟨e,B⟩
  · exact after_petal_edge A P ne
  · cases e
    · exact Or.inl (after_bridge_edge hL A (e:=true) B ne)
    · exact Or.inl (after_bridge_edge hL A (e:=false) B ne)

open Lean in
run_cmd do
  for d in [``petal_switch,``direction_of_bridge,``bridge_other_direction,
      ``after_petal_edge,``after_bridge_edge,``first_switch] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Switch
