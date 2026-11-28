import AK3TerminalSPSME3Potential
namespace AK3.Terminal.SPSM.E3Graph
open Verify.AtomicSemantics (Letter Word)

noncomputable section
open Classical

private def anchorShift {V W : Type} {G : Graph V} {T : Graph W}
    (P : Potential G T) (u : V) (c : ℕ) : ℤ :=
  if h : ∃ s, P.component u s=c then P.height u (Classical.choose h) else 0

def anchorPotential {V W : Type} {G : Graph V} {T : Graph W}
    (P : Potential G T) (u : V) (b : ℤ) : Potential G T where
  component := P.component
  height v s := P.height v s-anchorShift P u (P.component v s)+b
  edge_law a e := by
    obtain ⟨hc,hh⟩ := P.edge_law a e
    refine ⟨hc,?_⟩
    simp only [hc,hh]
    ring

theorem anchor_at {V W : Type} {G : Graph V} {T : Graph W} (P : Potential G T)
    (flat : FibreFlat P) (u : V) (b : ℤ) (s : W) : (anchorPotential P u b).height u s=b := by
  change P.height u s-anchorShift P u (P.component u s)+b=b
  unfold anchorShift
  split
  · rename_i h
    rw [flat u (Classical.choose h) s (Classical.choose_spec h)]
    simp
  · rename_i h
    exact (h ⟨s,rfl⟩).elim

theorem charge_flip (a : Letter) : charge (flip a)= -(charge a) := by
  rcases a with ⟨i,s⟩
  fin_cases i <;> cases s <;> decide

def attachedEdge {V U : Type} (G : Graph V) (J : Graph U)
    (u : V) (v : U) (a : Letter) : V ⊕ U → Letter → Option (V ⊕ U)
  | .inl p,c => if p=u ∧ c=a then some (.inr v) else (G.edge p c).map Sum.inl
  | .inr p,c => if p=v ∧ c=flip a then some (.inl u) else (J.edge p c).map Sum.inr

section
variable {V U W : Type} {G : Graph V} {J : Graph U} {T : Graph W} {u : V} {v : U} {a : Letter}

theorem attached_fwd : attachedEdge G J u v a (.inl u) a=some (.inr v) := by
  simp [attachedEdge]

theorem attached_rev : attachedEdge G J u v a (.inr v) (flip a)=some (.inl u) := by
  simp [attachedEdge]

theorem attached_left (no : G.edge u a=none) {p q : V} {c : Letter}
    (e : G.edge p c=some q) : attachedEdge G J u v a (.inl p) c=some (.inl q) := by
  have z : ¬(p=u ∧ c=a) := by
    rintro ⟨rfl,rfl⟩
    simp [no] at e
  simp [attachedEdge,z,e]

theorem attached_right (no : J.edge v (flip a)=none) {p q : U} {c : Letter}
    (e : J.edge p c=some q) : attachedEdge G J u v a (.inr p) c=some (.inr q) := by
  have z : ¬(p=v ∧ c=flip a) := by
    rintro ⟨rfl,rfl⟩
    simp [no] at e
  simp [attachedEdge,z,e]

theorem attached_cases {p q : V ⊕ U} {c : Letter}
    (e : attachedEdge G J u v a p c=some q) :
    (p=.inl u ∧ q=.inr v ∧ c=a) ∨
    (p=.inr v ∧ q=.inl u ∧ c=flip a) ∨
    (∃ l r, p=.inl l ∧ q=.inl r ∧ G.edge l c=some r) ∨
    (∃ l r, p=.inr l ∧ q=.inr r ∧ J.edge l c=some r) := by
  cases p with
  | inl p =>
    by_cases b : p=u ∧ c=a
    · obtain ⟨rfl,rfl⟩ := b
      exact Or.inl ⟨rfl,(Option.some.inj (attached_fwd.symm.trans e)).symm,rfl⟩
    · cases h : G.edge p c with
      | none => simp [attachedEdge,b,h] at e
      | some r =>
        have f : Sum.inl r=q := by simpa [attachedEdge,b,h] using e
        exact Or.inr (Or.inr (Or.inl ⟨p,r,rfl,f.symm,h⟩))
  | inr p =>
    by_cases b : p=v ∧ c=flip a
    · obtain ⟨rfl,rfl⟩ := b
      exact Or.inr (Or.inl ⟨rfl,(Option.some.inj (attached_rev.symm.trans e)).symm,rfl⟩)
    · cases h : J.edge p c with
      | none => simp [attachedEdge,b,h] at e
      | some r =>
        have f : Sum.inr r=q := by simpa [attachedEdge,b,h] using e
        exact Or.inr (Or.inr (Or.inr ⟨p,r,rfl,f.symm,h⟩))

def graft (left : G.edge u a=none) (right : J.edge v (flip a)=none) : Graph (V ⊕ U) where
  edge := attachedEdge G J u v a
  back {p q c} h := by
    rcases attached_cases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨p,q,rfl,rfl,e⟩|⟨p,q,rfl,rfl,e⟩
    · exact attached_rev
    · rw [flip_flip]
      exact attached_fwd
    · exact attached_left left (G.back e)
    · exact attached_right right (J.back e)

theorem graft_left (left : G.edge u a=none) (right : J.edge v (flip a)=none) :
    Hom G (graft left right) Sum.inl := by intro p q c e; exact attached_left (J:=J) (v:=v) left e

theorem graft_right (left : G.edge u a=none) (right : J.edge v (flip a)=none) :
    Hom J (graft left right) Sum.inr := by intro p q c e; exact attached_right (G:=G) (u:=u) right e

def graftPotential {l : G.edge u a=none} {r : J.edge v (flip a)=none}
    (L : Potential G T) (R : Potential J T) (b : ℤ)
    (hl : ∀ s,L.height u s=b) (hr : ∀ s,R.height v s=b+charge a) :
    Potential (graft l r) T where
  component _ _ := 0
  height p s := p.elim (fun q=>L.height q s) (fun q=>R.height q s)
  edge_law {p q s t c} h k := by
    refine ⟨rfl,?_⟩
    rcases attached_cases h with ⟨rfl,rfl,eq⟩|⟨rfl,rfl,eq⟩|⟨p,q,rfl,rfl,e⟩|⟨p,q,rfl,rfl,e⟩
    · subst c
      change R.height v t=L.height u s+charge a
      rw [hl,hr]
    · subst c
      change L.height u t=R.height v s+charge (flip a)
      rw [hl,hr,charge_flip]
      omega
    · exact (L.edge_law e k).2
    · exact (R.edge_law e k).2
end

open Lean in
run_cmd do
  for d in [``anchor_at,``graft_left,``graft_right,``graftPotential] do
    let qs ← Lean.collectAxioms d
    unless qs.all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {qs}"
end
end AK3.Terminal.SPSM.E3Graph
