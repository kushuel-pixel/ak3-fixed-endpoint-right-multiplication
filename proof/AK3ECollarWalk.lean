import AK3ECollarLongGraph

namespace AK3.ESymbolic.Long
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

inductive Walk (R : V → Letter → V → Prop) : V → Word → V → Prop
  | nil (u) : Walk R u [] u
  | cons {u t v a w} : R u a t → Walk R t w v → Walk R u (a::w) v

theorem asWalk {f n L} (hL : Legal f n L) {u v w}
    (h : (graph hL).walk u w=some v) : Walk (Step n L) u w v := by
  induction w generalizing u with
  | nil => cases h; exact .nil _
  | cons a w ih =>
    change ((chooseEdge n L u a).bind (fun t => (graph hL).walk t w))=some v at h
    cases e : chooseEdge n L u a with
    | none => simp [e] at h
    | some t => exact .cons ((chooseEdge_iff hL).mp e) (ih (by simpa [e] using h))

theorem walk_map {Z : Type} (G : Graph Z) (F : V→Z) {R}
    (hedge : ∀ {u v a}, R u a v → G.edge (F u) a=some (F v))
    {u v w} (h : Walk R u w v) : G.walk (F u) w=some (F v) := by
  induction h with
  | nil => rfl
  | cons a _ ih => simpa [Graph.walk,hedge a] using ih

theorem Walk.append {R u t v a b}
    (h : Walk R u a t) (k : Walk R t b v) : Walk R u (a++b) v := by
  induction h with
  | nil => exact k
  | cons s _ ih => exact .cons s (ih k)

abbrev NoBack (w : Word) : Prop := List.IsChain (fun a b : Letter => b≠flip a) w

theorem noBack_tail {a w} (h : NoBack (a::w)) : NoBack w :=
  List.IsChain.tail h

theorem noBack_pair {a b w} (h : NoBack (a::b::w)) : b≠flip a :=
  List.isChain_cons_cons.mp h |>.1

theorem noBack_factor (p b q : Word) (h : NoBack (p++b++q)) : NoBack b := by
  induction p with
  | nil =>
    exact List.IsChain.prefix h (List.prefix_append b q)
  | cons a p ih => exact ih (noBack_tail h)

theorem period_noBack : ∀ i sg, NoBack (Short.period i sg) := by decide +kernel

def PetalStep : V→Letter→V→Prop := fun u a v =>
  ∃ s t, u=.inl s ∧ v=.inl t ∧ petal s a=some t

def BridgeStep (n : ℕ) (L : ℕ→Letter) (d : Bool) : V→Letter→V→Prop :=
  fun u a v => ∃ j<n, if d then
    u=pos n (j+1) ∧ v=pos n j ∧ a=flip (L j)
    else u=pos n j ∧ v=pos n (j+1) ∧ a=L j

def AnyBridge (n : ℕ) (L : ℕ→Letter) : V→Letter→V→Prop :=
  fun u a v => ∃ d, BridgeStep n L d u a v

theorem step_split {n L u a v} (h : Step n L u a v) : PetalStep u a v ∨ AnyBridge n L u a v := by
  rcases step_cases h with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨false,h⟩
  · exact Or.inr ⟨true,h⟩

theorem adjacent_bridge {n L u t v a b d e}
    (h : BridgeStep n L d u a t) (k : BridgeStep n L e t b v)
    (hab : b≠flip a) : d=e := by
  cases d <;> cases e
  · rfl
  · obtain ⟨i,_,_,ei,rfl⟩ := h
    obtain ⟨j,_,ej,_,rfl⟩ := k
    have : i+1=j+1 := pos_inj n (ei.symm.trans ej)
    have : i=j := by omega
    exact False.elim (hab (by rw [this]))
  · obtain ⟨i,_,_,ei,rfl⟩ := h
    obtain ⟨j,_,ej,_,rfl⟩ := k
    have : i=j := pos_inj n (ei.symm.trans ej)
    exact False.elim (hab (by rw [this,AK3.Terminal.SPSM.E3Graph.flip_flip]))
  · rfl

theorem bridge_uniform {n L u t v a w d} (head : BridgeStep n L d u a t)
    (tail : Walk (AnyBridge n L) t w v) (h : NoBack (a::w)) :
    Walk (BridgeStep n L d) u (a::w) v := by
  induction tail generalizing u a d with
  | nil => exact .cons head (.nil _)
  | cons edge _ ih =>
    obtain ⟨e,he⟩ := edge
    have de := adjacent_bridge head he (noBack_pair h)
    subst e
    exact .cons head (ih he (noBack_tail h))
    /- cases ih he (noBack_tail h) with
    | cons nxt rest => exact .cons head (.cons nxt rest) -/

theorem bridge_letters {f n L u v w d}
    (hL : Legal f n L) (hb : Walk (BridgeStep n L d) u w v) :
    ∀ a∈w, a ∈ Short.orientedAlphabet f d := by
  induction hb with
  | nil => simp
  | @cons _ _ _ b _ he _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · cases d
      · obtain ⟨j,hj,_,_,rfl⟩ := he
        exact hL.1 j hj
      · obtain ⟨j,hj,_,_,rfl⟩ := he
        exact List.mem_map.mpr ⟨L j,hL.1 j hj,rfl⟩
    · exact ih a ha

theorem noBridgeOnlyPeriod {f n L u v} (hL : Legal f n L) (i : Short.PetalStart)
    (sg : Bool) : ¬ Walk (AnyBridge n L) u (Short.period i sg) v := by
  intro h
  cases ew : Short.period i sg with
  | nil =>
    have := Short.petal_period_all_letters i sg (0,true)
    simp [ew] at this
  | cons a w =>
    rw [ew] at h
    cases h with
    | cons hd ht =>
      obtain ⟨d,hd⟩ := hd
      have hn := period_noBack i sg
      rw [ew] at hn
      have hall := bridge_letters hL (bridge_uniform hd ht hn)
      have miss : ∀ (f : Short.Family) (d : Bool), ∃ a : Letter,
          a ∉ Short.orientedAlphabet f d := by decide +kernel
      obtain ⟨b,hb⟩ := miss f d
      apply hb
      exact hall b (ew ▸ Short.petal_period_all_letters i sg b)

open Lean in
run_cmd do
  for d in [``asWalk,``walk_map,``noBack_factor,``period_noBack,``bridge_uniform,``bridge_letters,
      ``noBridgeOnlyPeriod] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Long
