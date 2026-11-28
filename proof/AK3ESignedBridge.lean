import AK3ESignedGraft

namespace AK3.ESignedLoops
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph
open FreeGroup
noncomputable section

private def isolated : Graph Unit where
  edge _ _ := none
  back h := by contradiction

private theorem isolated_noSigned : NoSignedLoops isolated := by
  intro s v w h _
  cases w with
  | nil => exact (h rfl).elim
  | cons a w => intro e; cases e

structure SignedConnector {V U : Type} (G : Graph V) (R : Graph U)
    (u : V) (v : U) (w : Word) where
  State : Type
  graph : Graph State
  left : V→State
  right : U→State
  left_hom : Hom G graph left
  right_hom : Hom R graph right
  path : graph.walk (left u) w=some (right v)
  no_signed : NoSignedLoops graph

/-- A disjoint connector of any nonempty freely reduced length preserves
absence of sign-selected cycles in both source copies. -/
theorem arbitrary_signed_bridge {U : Type} {R : Graph U}
    (HR : NoSignedLoops R) (v : U) (w : Word) :
    ∀ {V : Type} {G : Graph V} (_HG : NoSignedLoops G) (u : V),
    w≠[] → IsReduced w →
    (∀ a q, w=a::q → G.edge u a=none) →
    (∀ p a, w=p++[flip a] → R.edge v a=none) →
    Nonempty (SignedConnector G R u v w) := by
  induction w with
  | nil => intro V G HG u h; exact (h rfl).elim
  | cons a tail ih =>
    intro V G HG u _ red noL noR
    have le : G.edge u a=none := noL a tail rfl
    cases tail with
    | nil =>
      have ri : R.edge v (flip a)=none := noR [] (flip a) (by simp)
      exact ⟨⟨V⊕U,graft le ri,Sum.inl,Sum.inr,graft_left le ri,graft_right le ri,
        by change (attachedEdge G R u v a (.inl u) a).bind some=some (.inr v)
           rw [attached_fwd]; rfl,
        graft_noSigned le ri HG HR⟩⟩
    | cons c q =>
      have rd := isReduced_cons_cons.mp red
      have different : c≠flip a := by
        intro ce
        have hs := rd.1 (show a.1=c.1 by rw [ce];rfl)
        cases a with
        | mk i j => rw [ce] at hs; cases j <;> contradiction
      let S : Graph (V⊕Unit) := graft (J:=isolated) (v:=()) le rfl
      have HS : NoSignedLoops S := graft_noSigned le rfl HG isolated_noSigned
      have next : S.edge (.inr ()) c=none := by
        change attachedEdge G isolated u () a (.inr ()) c=none
        simp [attachedEdge, different, isolated]
      have eR (p : Word) (x : Letter) (t : c::q=p++[flip x]) :
          R.edge v x=none := noR (a::p) x (congrArg (List.cons a) t)
      obtain ⟨D⟩ := ih HS (.inr ()) (by simp) rd.2
        (fun x t e=>by cases e; exact next) eR
      have ht : S.edge (.inl u) a=some (.inr ()) := attached_fwd (J:=isolated)
      have front := D.left_hom ht
      refine ⟨⟨D.State,D.graph,D.left ∘ Sum.inl,D.right,?_,D.right_hom,?_,D.no_signed⟩⟩
      · intro w' t x e
        exact D.left_hom (attached_left (J:=isolated) (v:=()) le e)
      · change (D.graph.edge (D.left (.inl u)) a).bind
          (fun z=>D.graph.walk z (c::q))=some (D.right v)
        rw [front]
        exact D.path

end
open Lean in
run_cmd do
  for d in [``arbitrary_signed_bridge] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESignedLoops
