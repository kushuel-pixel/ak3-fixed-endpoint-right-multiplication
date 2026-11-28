import AK3ESignedLoopsCore
import AK3TerminalSPSME3Graft

namespace AK3.ESignedLoops
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

theorem opposite_sign_impossible {σ : Fin 2→Bool} {w : Word}
    (h : Signed σ w) (a : Letter) (ha : a∈w) (hb : flip a∈w) : False := by
  have ha' := h a ha
  have hb' := h (flip a) hb
  have eq := ha'.trans hb'.symm
  rcases a with ⟨a,b⟩
  cases b <;> simp [AK3.Terminal.SPSM.E3Graph.flip] at eq

def graftWalkShape {V U : Type} (G : Graph V) (R : Graph U) (a : Letter)
    (w : Word) (p q : V⊕U) : Prop :=
  match p,q with
  | .inl x,.inl y => G.walk x w=some y
  | .inr x,.inr y => R.walk x w=some y
  | .inl _,.inr _ => a∈w
  | .inr _,.inl _ => flip a∈w

theorem graftWalkShape_spec {V U : Type} {G : Graph V} {R : Graph U}
    {u : V} {v : U} {a : Letter} (l : G.edge u a=none) (r : R.edge v (flip a)=none)
    {σ : Fin 2→Bool} {w : Word} {p q : V⊕U}
    (h : Signed σ w) (rd : (graft l r).walk p w=some q) :
    graftWalkShape G R a w p q := by
  induction w generalizing p with
  | nil =>
    have e : p=q := Option.some.inj rd
    subst q
    cases p <;> rfl
  | cons c w ih =>
    obtain ⟨t,hp,ht⟩ := walk_split (graft l r)
      (show (graft l r).walk p ([c]++w)=some q from rd)
    have ed : attachedEdge G R u v a p c=some t := by
      simpa [Graph.walk,graft] using hp
    have rem := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ht
    rcases attached_cases ed with ⟨rfl,rfl,ec⟩|⟨rfl,rfl,ec⟩|⟨x,y,rfl,rfl,e⟩|⟨x,y,rfl,rfl,e⟩
    · subst c
      cases q with
      | inl z =>
        exact (opposite_sign_impossible h a List.mem_cons_self (List.mem_cons_of_mem _ rem)).elim
      | inr z => exact List.mem_cons_self
    · subst c
      cases q with
      | inl z => exact List.mem_cons_self
      | inr z =>
        exact (opposite_sign_impossible h a (List.mem_cons_of_mem _ rem) List.mem_cons_self).elim
    · cases q with
      | inl z =>
        change G.walk x (c::w)=some z
        simpa only [graftWalkShape,Graph.walk,e,Option.bind_some] using rem
      | inr z => exact List.mem_cons_of_mem _ rem
    · cases q with
      | inl z => exact List.mem_cons_of_mem _ rem
      | inr z =>
        change R.walk x (c::w)=some z
        simpa only [graftWalkShape,Graph.walk,e,Option.bind_some] using rem

/-- A genuine bridge edge cannot contribute to a sign-selected cycle.
No finite bound nor rank certificate for the input graphs is required. -/
theorem graft_noSigned {V U : Type} {G : Graph V} {R : Graph U}
    {u : V} {v : U} {a : Letter} (l : G.edge u a=none) (r : R.edge v (flip a)=none)
    (hg : NoSignedLoops G) (hr : NoSignedLoops R) : NoSignedLoops (graft l r) := by
  intro σ q w hn hw he
  have z := graftWalkShape_spec l r hw he
  cases q with
  | inl q => exact hg σ q w hn hw z
  | inr q => exact hr σ q w hn hw z

open Lean in
run_cmd do
  for d in [``opposite_sign_impossible,``graftWalkShape_spec,``graft_noSigned] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESignedLoops
