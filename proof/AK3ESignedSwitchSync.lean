import AK3ESignedSwitchPair

namespace AK3.ESymbolic.Switch
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open Long
open FreeGroup (invRev)
open AK3.EUniqueBridge.Fixture (x X y Y)

theorem noBack_inverse {w : Word} (h : NoBack w) : NoBack (invRev w) := by
  change ((w.map AK3.Terminal.SPSM.E3Graph.flip).reverse).IsChain (fun a b => b≠flip a)
  rw [List.isChain_reverse,List.isChain_map]
  apply h.imp
  intro a b hab hx
  apply hab
  simpa only [AK3.Terminal.SPSM.E3Graph.flip_flip] using hx.symm

theorem inverse_letter_mem {w : Word} {a : Letter} (h : a∈w) : flip a∈invRev w := by
  change flip a∈(w.map AK3.Terminal.SPSM.E3Graph.flip).reverse
  rw [List.mem_reverse]
  exact List.mem_map.mpr ⟨a,h,rfl⟩

/-- In the two readings of `pre ++ [a] ++ post`, the selected occurrence
of `a` is an actual bridge edge in each coordinate. -/
def BothBridge {n L} (hL : Legal 2 n L) (d : Bool)
    (l r : V) (pre : Word) (a : Letter) (post : Word) : Prop :=
  ∃ s t u v p q, (graph hL).walk l pre=some s ∧ (graph hL).walk r pre=some t ∧
    Bridge n L d s a u ∧ Bridge n L d t a v ∧
    (graph hL).walk u post=some p ∧ (graph hL).walk v post=some q

theorem both_bridge_same_sign {n L d l r pre a post} (hL : Legal 2 n L)
    (neq : l≠r) (good : NoBack (pre++[a]++post))
    (witness : BothBridge hL d l r pre a post) :
    ∀ b∈pre++[a]++post, sign b=d := by
  obtain ⟨s,t,u,v,p,q,lp,rp,AB,BB,la,ra⟩ := witness
  have ns : s≠t := fun E => neq ((AK3.EUniqueBridge.walk_same_end_iff _ lp rp).mpr E)
  have asStep {s t a} (b : Bridge n L d s a t) : Step n L s a t := by
    cases d
    · obtain ⟨i,hi,rfl,rfl,rfl⟩ := b
      exact .backward i hi
    · obtain ⟨i,hi,rfl,rfl,rfl⟩ := b
      exact .forward i hi
  have nu : u≠v := step_distinct hL (asStep AB) (asStep BB) ns
  have gn : NoBack (a::post) := by
    simpa only [List.singleton_append] using noBack_factor pre ([a]++post) []
      (by simpa only [List.append_nil,List.append_assoc] using good)
  have forward := pair_follow hL (Or.inl ⟨s,AB⟩) (Or.inl ⟨t,BB⟩) nu
    (asWalk hL la) (asWalk hL ra) gn
  have ni : invRev (pre++[a]++post)=invRev post++[flip a]++invRev pre := by
    simp only [FreeGroup.invRev_append,inv_single,List.append_assoc]
  have rev := noBack_inverse good
  rw [ni] at rev
  have gr : NoBack (flip a::invRev pre) := by
    simpa only [List.singleton_append] using noBack_factor (invRev post) ([flip a]++invRev pre) []
      (by simpa only [List.append_nil,List.append_assoc] using rev)
  have backward := pair_follow hL (Or.inl ⟨u,bridge_other_direction AB⟩)
    (Or.inl ⟨v,bridge_other_direction BB⟩) ns
    (asWalk hL (walk_inv _ lp)) (asWalk hL (walk_inv _ rp)) gr
  intro b hb
  rcases List.mem_append.mp hb with H | H
  · rcases List.mem_append.mp H with H | H
    · have eq := backward _ (inverse_letter_mem H)
      rw [flip_sign] at eq
      cases d <;> cases z : sign b <;> simp_all
    · obtain rfl := List.mem_singleton.mp H
      exact direction_of_bridge hL AB
  · exact forward b H

theorem both_bridge_signed {n L d l r pre a post} (hL : Legal 2 n L)
    (neq : l≠r) (good : NoBack (pre++[a]++post))
    (witness : BothBridge hL d l r pre a post) :
    (d=true ∧ ∀ b∈pre++[a]++post, b=x ∨ b=Y) ∨
    (d=false ∧ ∀ b∈pre++[a]++post, b=X ∨ b=y) := by
  have h := both_bridge_same_sign hL neq good witness
  cases d
  · exact Or.inr ⟨rfl,fun b hb => (signed_pair b).2.mp (h b hb)⟩
  · exact Or.inl ⟨rfl,fun b hb => (signed_pair b).1.mp (h b hb)⟩

theorem both_bridge_direction_forced {n L d e u v p q a} (hL : Legal 2 n L)
    (H : Bridge n L d u a v) (K : Bridge n L e p a q) : d=e :=
  (direction_of_bridge hL H).symm.trans (direction_of_bridge hL K)

open Lean in
run_cmd do
  for d in [``noBack_inverse,``both_bridge_same_sign,``both_bridge_signed,
      ``both_bridge_direction_forced] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Switch
