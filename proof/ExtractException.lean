import WeightedLeaf

namespace AK3.SSeven.FreeCap.Incidence
open Equiv
variable {L R J A : Type} [Finite L] [Finite R] [Fintype J] [AddCommGroup A]
variable (l : J → L) (r : J → R) (w : J → A)

omit [Finite L] [Finite R] [Fintype J] in
theorem left_neighbor {k : L} {x : IncNodes L R (Active w)}
    (adj : (ActiveGraph l r w).Adj (lp k) x) :
    ∃ j : Active w, l j.val=k ∧ x=mid j := by
  unfold ActiveGraph incidenceGraph at adj
  rw [SimpleGraph.fromEdgeSet_adj] at adj
  obtain ⟨⟨j,b⟩,e⟩ := adj.1
  rcases Sym2.eq_iff.mp e with ⟨u,v⟩|⟨u,v⟩
  · cases b
    · exact ⟨j,Sum.inl.inj (Sum.inl.inj u),v.symm⟩
    · cases u
  · cases v

omit [Finite L] [Finite R] [Fintype J] in
theorem right_neighbor {k : R} {x : IncNodes L R (Active w)}
    (adj : (ActiveGraph l r w).Adj (rp k) x) :
    ∃ j : Active w, r j.val=k ∧ x=mid j := by
  unfold ActiveGraph incidenceGraph at adj
  rw [SimpleGraph.fromEdgeSet_adj] at adj
  obtain ⟨⟨j,b⟩,e⟩ := adj.1
  rcases Sym2.eq_iff.mp e with ⟨u,v⟩|⟨u,v⟩
  · cases b
    · cases u
    · exact ⟨j,Sum.inr.inj (Sum.inl.inj u),v.symm⟩
  · cases v

omit [Finite L] [Finite R] [Fintype J] in
theorem mid_not_leaf (j : Active w) :
    ¬(∃! x, (ActiveGraph l r w).Adj (mid j) x) := by
  rintro ⟨x,hx,uniq⟩
  have hl : (ActiveGraph l r w).Adj (mid j) (lp (l j.val)) := (mid_adj _ _ (j,false)).symm
  have hr : (ActiveGraph l r w).Adj (mid j) (rp (r j.val)) := (mid_adj _ _ (j,true)).symm
  have e := (uniq _ hl).trans (uniq _ hr).symm
  simp [lp,rp] at e

open scoped Classical in
/-- In an acyclic incidence graph, a single nonzero marked regional sum
and zero ordinary regional sums force a component incident with exactly
one nonzero boundary. Zero boundaries may remain in that component. -/
theorem extract_component [DecidableEq R] (acyclic : (incidenceGraph l r).IsAcyclic)
    (marked : R) (v : A) (nonzero : v≠0)
    (balance : ∀ y : R, (∑ j : J, if r j=y then w j else 0) =
      if y=marked then v else 0) :
    ∃ (k : L) (j : J), l j=k ∧ w j≠0 ∧ ∀ i : J, l i=k → i≠j → w i=0 := by
  classical
  have seed : Nonempty (Active w) := by
    by_contra h
    have zero (x : J) : w x=0 := by by_contra hx; exact h ⟨⟨x,hx⟩⟩
    exact nonzero (by simpa [zero] using (balance marked).symm)
  obtain ⟨seed⟩ := seed
  obtain ⟨a,b,ne,al,bl⟩ := active_leaf_exists l r w (active_acyclic l r w acyclic) seed
  obtain ⟨g,gn,leaf⟩ : ∃ g : IncNodes L R (Active w),
      g ≠ rp marked ∧ ∃! x, (ActiveGraph l r w).Adj g x := by
    by_cases h : a=rp marked
    · exact ⟨b,fun e => ne (h.trans e.symm),bl⟩
    · exact ⟨a,h,al⟩
  rcases g with (k|k)|j
  · obtain ⟨x,hx,one⟩ := leaf
    obtain ⟨j,lj,rfl⟩ := left_neighbor l r w hx
    refine ⟨k,j.val,lj,j.property,?_⟩
    intro i li ni
    by_contra nz
    let ii : Active w := ⟨i,nz⟩
    have hi : (ActiveGraph l r w).Adj (lp k) (mid ii) := by
      rw [←li]
      exact mid_adj _ _ (ii,false)
    exact ni (congrArg Subtype.val (Sum.inr.inj (one _ hi)))
  · obtain ⟨x,hx,one⟩ := leaf
    obtain ⟨j,rj,rfl⟩ := right_neighbor l r w hx
    have ne : k≠marked := fun e => gn (congrArg rp e)
    have total := balance k
    rw [ite_eq_right ne] at total
    rw [Finset.sum_eq_single j.val] at total
    · exact False.elim (j.property (by simpa [rj] using total))
    · intro i _ hi
      by_cases e : r i=k
      · rw [ite_eq_left e]
        by_contra ni
        let z : Active w := ⟨i,ni⟩
        have adj : (ActiveGraph l r w).Adj (rp k) (mid z) := by
          rw [←e]
          exact mid_adj _ _ (z,true)
        exact hi (congrArg Subtype.val (Sum.inr.inj (one _ adj)))
      · exact ite_eq_right e
    · simp
  · exact False.elim (mid_not_leaf l r w j leaf)

#print axioms extract_component
end AK3.SSeven.FreeCap.Incidence
