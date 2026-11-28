import ActualCount
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace AK3.SSeven.FreeCap.Incidence
open Equiv
variable {L R J : Type} (left : J → L) (right : J → R)
abbrev IncNodes (L R J : Type) := (L⊕R)⊕J
def lp (x : L) : IncNodes L R J := .inl (.inl x)
def rp (x : R) : IncNodes L R J := .inl (.inr x)
def mid (j : J) : IncNodes L R J := .inr j
def sideNode (e : J×Bool) : IncNodes L R J :=
  if e.2 then rp (right e.1) else lp (left e.1)
def halfEdge (e : J×Bool) : Sym2 (IncNodes L R J) :=
  s(sideNode left right e,mid e.1)

def incidenceGraph : SimpleGraph (IncNodes L R J) :=
  SimpleGraph.fromEdgeSet (Set.range (halfEdge left right))

theorem half_ne (e : J×Bool) : sideNode left right e ≠ mid e.1 := by
  obtain ⟨_,b⟩ := e
  cases b <;> simp [sideNode,lp,rp,mid]

theorem mid_adj (e : J×Bool) : (incidenceGraph left right).Adj (sideNode left right e) (mid e.1) := by
  unfold incidenceGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨e,rfl⟩,half_ne left right e⟩

theorem half_inj : Function.Injective (halfEdge left right) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  rcases Sym2.eq_iff.mp h with ⟨e,f⟩ | ⟨e,f⟩
  · have ac : a=c := Sum.inr.inj f
    subst c
    cases b <;> cases d <;> simp [sideNode,lp,rp] at e ⊢
  · cases b <;> simp [sideNode,lp,rp,mid] at e

theorem edge_exact : (incidenceGraph left right).edgeSet = Set.range (halfEdge left right) := by
  unfold incidenceGraph
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  constructor
  · exact And.left
  · rintro ⟨p,rfl⟩
    exact ⟨⟨p,rfl⟩,by simpa [halfEdge,Sym2.diagSet] using half_ne left right p⟩

theorem half_card : Nat.card (incidenceGraph left right).edgeSet=2*Nat.card J := by
  rw [edge_exact]
  let e := Equiv.ofInjective (halfEdge left right) (half_inj left right)
  rw [←Nat.card_congr e,Nat.card_prod]
  have b : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [b,Nat.mul_comm]

theorem incidence_is_tree [Finite L] [Finite R] [Finite J]
    (conn : (incidenceGraph left right).Connected)
    (num : Nat.card J+1 = Nat.card L+Nat.card R) :
    (incidenceGraph left right).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  rw [half_card,Nat.card_sum,Nat.card_sum]
  omega

#print axioms half_card
#print axioms incidence_is_tree
end AK3.SSeven.FreeCap.Incidence
