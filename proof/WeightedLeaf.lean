import SummedCharges

namespace AK3.SSeven.FreeCap.Incidence
open Equiv
variable {L R J A : Type} [Finite L] [Finite R] [Fintype J] [AddCommGroup A]
variable (l : J → L) (r : J → R) (w : J → A)

abbrev Active := {j : J // w j≠0}
abbrev ActiveGraph := incidenceGraph (fun j : Active w => l j.val) (fun j : Active w => r j.val)

def injectActive : IncNodes L R (Active w) → IncNodes L R J :=
  Sum.map id Subtype.val

omit [Finite L] [Finite R] [Fintype J] in
theorem active_acyclic (t : (incidenceGraph l r).IsAcyclic) :
    (ActiveGraph l r w).IsAcyclic := by
  let f : (ActiveGraph l r w) →g (incidenceGraph l r) :=
    { toFun := injectActive w
      map_rel' := by
        intro u v h
        change (incidenceGraph (fun j : Active w => l j.val) (fun j : Active w => r j.val)).Adj u v at h
        unfold incidenceGraph at h
        rw [SimpleGraph.fromEdgeSet_adj] at h
        obtain ⟨⟨j,b⟩,eq⟩ := h.1
        have x := mid_adj l r (j.val,b)
        rcases Sym2.eq_iff.mp eq with ⟨e,g⟩|⟨e,g⟩
        · cases b <;> simpa [←e,←g,injectActive,sideNode,lp,rp,mid] using x
        · cases b <;> simpa [←e,←g,injectActive,sideNode,lp,rp,mid] using x.symm }
  apply SimpleGraph.IsAcyclic.comap f _ t
  intro x y e
  cases x <;> cases y <;> simp_all [f,injectActive]
  exact Subtype.ext e

theorem active_leaf_exists (t : (ActiveGraph l r w).IsAcyclic) (seed : Active w) :
    ∃ x y : IncNodes L R (Active w), x≠y ∧
      (∃! z, (ActiveGraph l r w).Adj x z) ∧ (∃! z, (ActiveGraph l r w).Adj y z) := by
  classical
  let G := ActiveGraph l r w
  let c := G.connectedComponentMk (mid seed)
  have adj : G.Adj (lp (l seed.val)) (mid seed) := mid_adj _ _ (seed,false)
  have same : G.connectedComponentMk (lp (l seed.val))=c :=
    SimpleGraph.ConnectedComponent.eq.mpr adj.reachable
  let x : c.supp := ⟨lp (l seed.val),(SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr same⟩
  let y : c.supp := ⟨mid seed,(SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
  let : Nontrivial c.supp := ⟨⟨x,y,by
    intro e
    have h := congrArg (fun v : c.supp => v.val) e
    change lp (l seed.val)=mid seed at h
    simp [lp,mid] at h⟩⟩
  let : c.toSimpleGraph.LocallyFinite := fun _ => Fintype.ofFinite _
  obtain ⟨a,b,ne,ha,hb⟩ := (t.isTree_connectedComponent c).exists_ne_and_degree_eq_one
  have pull (v : c.supp) (h : c.toSimpleGraph.degree v=1) :
      ∃! z, G.Adj v.val z := by
    obtain ⟨z,hz,uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h
    refine ⟨z.val,hz,?_⟩
    intro u adj
    have mem : u∈c.supp := by
      apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      exact (SimpleGraph.ConnectedComponent.eq.mpr adj.symm.reachable).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v.property)
    exact congrArg Subtype.val (uniq ⟨u,mem⟩ adj)
  exact ⟨a.val,b.val,fun e => ne (Subtype.ext e),pull a ha,pull b hb⟩

#print axioms active_acyclic
#print axioms active_leaf_exists
end AK3.SSeven.FreeCap.Incidence
