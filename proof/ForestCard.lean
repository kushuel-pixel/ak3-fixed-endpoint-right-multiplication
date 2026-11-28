import SplitSeam
import IncGraph

namespace AK3.SSeven.FreeCap.SeamBoundary
open SimpleGraph
open scoped BigOperators
variable {V : Type}

def localEdge (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet :=
  fun ⟨c,e⟩ => ⟨e.val.map Subtype.val,by
    obtain ⟨⟨x,y⟩,he⟩ := Sym2.mk_surjective e.val
    change s(x,y)=e.val at he
    have h := e.property
    rw [←he] at h ⊢
    exact h⟩

theorem localEdge_bij (G : SimpleGraph V) : Function.Bijective (localEdge G) := by
  constructor
  · rintro ⟨c,e⟩ ⟨d,f⟩ h
    obtain ⟨⟨x,y⟩,ee⟩ := Sym2.mk_surjective e.val
    obtain ⟨⟨u,v⟩,ff⟩ := Sym2.mk_surjective f.val
    have h' := congrArg Subtype.val h
    change e.val.map Subtype.val = f.val.map Subtype.val at h'
    rw [←ee,←ff] at h'
    change s(x.val,y.val)=s(u.val,v.val) at h'
    have valX : G.connectedComponentMk x.val=c := (ConnectedComponent.mem_supp_iff _ _).mp x.property
    have equal : c=d := by
      rcases Sym2.eq_iff.mp h' with ⟨a,_⟩|⟨a,_⟩
      · rw [←valX,a]
        exact (ConnectedComponent.mem_supp_iff _ _).mp u.property
      · rw [←valX,a]
        exact (ConnectedComponent.mem_supp_iff _ _).mp v.property
    subst d
    congr 1
    apply Subtype.ext
    rw [←ee,←ff]
    apply Sym2.eq_iff.mpr
    rcases Sym2.eq_iff.mp h' with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨Subtype.ext a,Subtype.ext b⟩
    · exact .inr ⟨Subtype.ext a,Subtype.ext b⟩
  · intro z
    obtain ⟨⟨x,y⟩,ee⟩ := Sym2.mk_surjective z.val
    have a : G.Adj x y := by
      have h := z.property
      rwa [←ee] at h
    let c := G.connectedComponentMk x
    let x' : c := ⟨x,ConnectedComponent.connectedComponentMk_mem⟩
    let y' : c := ⟨y,c.mem_supp_of_adj_mem_supp x'.property a⟩
    refine ⟨⟨c,⟨s(x',y'),a⟩⟩,Subtype.ext ?_⟩
    exact ee

theorem eqn_of_acyclic (G : SimpleGraph V) [Finite V] (h : G.IsAcyclic) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent=Nat.card V := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  let (c : G.ConnectedComponent) := Fintype.ofFinite c
  let (c : G.ConnectedComponent) := Fintype.ofFinite c.toSimpleGraph.edgeSet
  let E := Equiv.ofBijective (localEdge G) (localEdge_bij G)
  let U : (Σ c : G.ConnectedComponent, c) ≃ V := {
    toFun v := v.2.val
    invFun v := ⟨G.connectedComponentMk v,⟨v,ConnectedComponent.connectedComponentMk_mem⟩⟩
    left_inv := by
      rintro ⟨c,v⟩
      have same := (ConnectedComponent.mem_supp_iff c v.val).mp v.property
      apply Sigma.ext same
      exact (Subtype.heq_iff_coe_eq (fun u => by change u ∈ G.connectedComponentMk v.val ↔ u ∈ c; rw [same])).mpr rfl
    right_inv _ := rfl }
  rw [←Nat.card_congr E,←Nat.card_congr U]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have csum : Fintype.card G.ConnectedComponent = ∑ _ : G.ConnectedComponent, (1 : Nat) := by simp
  rw [csum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have tree := h.isTree_connectedComponent c
  have exact := (isTree_iff_connected_and_card.mp tree).2
  simpa only [Nat.card_eq_fintype_card] using exact

/-- The finite Euler equality for a graph with any number of components
forces it to be a forest, by comparison with a spanning forest. -/
theorem acyclic_of_card (G : SimpleGraph V) [Finite V]
    (eq : Nat.card G.edgeSet + Nat.card G.ConnectedComponent=Nat.card V) :
    G.IsAcyclic := by
  obtain ⟨F,le,ac,same⟩ := G.exists_isAcyclic_reachable_eq_le
  have c : Nat.card F.ConnectedComponent=Nat.card G.ConnectedComponent := by
    change Nat.card (Quotient F.reachableSetoid)=Nat.card (Quotient G.reachableSetoid)
    have e : F.reachableSetoid=G.reachableSetoid := by
      ext a b
      change F.Reachable a b ↔ G.Reachable a b
      rw [same]
    rw [e]
  have ec := eqn_of_acyclic F ac
  classical
  rw [c] at ec
  have cnt : Nat.card F.edgeSet=Nat.card G.edgeSet := by omega
  let := Fintype.ofFinite V
  let := Classical.decRel F.Adj
  let := Classical.decRel G.Adj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ←edgeFinset_card, ←edgeFinset_card] at cnt
  have sub : F.edgeFinset⊆G.edgeFinset := by
    exact Finset.coe_subset.mp (by simpa using edgeSet_mono le)
  have e := Finset.eq_of_subset_of_card_le sub (by omega)
  have sameG : F=G := edgeFinset_inj.mp e
  exact sameG ▸ ac

#print axioms acyclic_of_card
end AK3.SSeven.FreeCap.SeamBoundary
