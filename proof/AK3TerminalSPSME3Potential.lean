import AK3TerminalSPSME3Walk

namespace AK3.Terminal.SPSM.E3Graph
open Verify.AtomicSemantics (Letter Word)
open FreeGroup

def charge (a : Letter) : ℤ := if a.1=0 then (if a.2 then 1 else -1) else 0
def tally (w : Word) : ℤ := (w.map charge).sum

theorem tally_append (a b : Word) : tally (a++b)=tally a+tally b := by
  simp [tally]

structure Potential {V W : Type} (G : Graph V) (H : Graph W) where
  component : V → W → ℕ
  height : V → W → ℤ
  edge_law : ∀ {u v : V} {s t : W} {a : Letter},
    G.edge u a=some v → H.edge s a=some t →
    component v t=component u s ∧ height v t=height u s+charge a

def FibreFlat {V W : Type} {G : Graph V} {H : Graph W} (P : Potential G H) : Prop :=
  ∀ u s t, P.component u s=P.component u t → P.height u s=P.height u t

theorem joint_walk {V W : Type} {G : Graph V} {H : Graph W} (P : Potential G H)
    {u v : V} {s t : W} {w : Word} (a : G.walk u w=some v)
    (b : H.walk s w=some t) :
    P.component v t=P.component u s ∧ P.height v t=P.height u s+tally w := by
  induction w generalizing u s with
  | nil =>
    have e : u=v := Option.some.inj a
    have r : s=t := Option.some.inj b
    subst v
    subst t
    simp [tally]
  | cons x w ih =>
    obtain ⟨u',e,ea⟩ := walk_split G (show G.walk u ([x]++w)=some v from a)
    obtain ⟨s',f,fb⟩ := walk_split H (show H.walk s ([x]++w)=some t from b)
    have e' : G.edge u x=some u' := by simpa [Graph.walk] using e
    have f' : H.edge s x=some s' := by simpa [Graph.walk] using f
    obtain ⟨hc,hh⟩ := P.edge_law e' f'
    obtain ⟨rc,rh⟩ := ih ea fb
    refine ⟨rc.trans hc,?_⟩
    simp only [tally,List.map_cons,List.sum_cons] at rh ⊢
    rw [rh,hh]
    omega

theorem joint_loop_zero {V W : Type} {G : Graph V} {H : Graph W} (P : Potential G H)
    {u : V} {s : W} {w : Word} (a : G.walk u w=some u) (b : H.walk s w=some s) :
    tally w=0 := by
  have h := (joint_walk P a b).2
  omega

theorem joint_return_zero {V W : Type} {G : Graph V} {H : Graph W} (P : Potential G H)
    (flat : FibreFlat P) {u : V} {s t : W} {w : Word}
    (a : G.walk u w=some u) (b : H.walk s w=some t) : tally w=0 := by
  obtain ⟨c,z⟩ := joint_walk P a b
  have h := flat u t s c
  omega

theorem cyclic_walk_of_loop {V : Type} (G : Graph V) {u : V} {a c : Word}
    (z : G.walk u (a++(c++invRev a))=some u) : ∃ v, G.walk v c=some v := by
  obtain ⟨v,hv,z⟩ := walk_split G z
  obtain ⟨t,ht,endp⟩ := walk_split G z
  have rev := walk_inv G endp
  rw [invRev_invRev] at rev
  have e : t=v := Option.some.inj (rev.symm.trans hv)
  exact ⟨v,e ▸ ht⟩

theorem loop_cyclic_core {V : Type} (G : Graph V) {u : V} {g : Verify.F} (h : g∈loops G u) :
    ∃ v, G.walk v (reduceCyclically g.toWord)=some v := by
  apply cyclic_walk_of_loop (a:=reduceCyclically.conjugator g.toWord) G
  rw [←List.append_assoc,reduceCyclically.conj_conjugator_reduceCyclically]
  exact h

theorem meeting_contains {V W : Type} {G : Graph V} {H : Graph W}
    {f g : V→W} (hf : Hom G H f) (hg : Hom G H g) {u v : V}
    (e : f u=g v) : loops G u ⊔ loops G v ≤ loops H (f u) := by
  apply sup_le (loops_hom hf u)
  rw [e]
  exact loops_hom hg v

open Lean in
run_cmd do
  for d in [``joint_loop_zero,``joint_return_zero,``loop_cyclic_core,``meeting_contains] do
    let used ← Lean.collectAxioms d
    unless used.all (fun v => [``propext,``Classical.choice,``Quot.sound].contains v) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Terminal.SPSM.E3Graph
