import FiberConnected

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv BandDeletion SewnCount
variable {D : Type} (p : Perm D) (tr : List (D×D)) (k : Components p tr)

abbrev CellPorts := Fiber (cls p tr) k
abbrev CellEdges := Fiber (eTag p tr) k

def localEdge (j : CellEdges p tr k) : CellPorts p tr k × CellPorts p tr k :=
  (⟨tr[j.val.val].1,j.property⟩,⟨tr[j.val.val].2,(edge_same p tr j.val).symm.trans j.property⟩)

noncomputable def localPairs : List (CellPorts p tr k × CellPorts p tr k) := by
  classical
  letI := Fintype.ofFinite (CellEdges p tr k)
  exact (Finset.univ.toList : List (CellEdges p tr k)).map (localEdge p tr k)

theorem local_e_count : (localPairs p tr k).length = Nat.card (CellEdges p tr k) := by
  classical
  rw [@Nat.card_eq_fintype_card (CellEdges p tr k) (Fintype.ofFinite _)]
  unfold localPairs
  simp only [List.length_map,Finset.length_toList,Finset.card_univ]

theorem local_mem_iff (a b : CellPorts p tr k) :
    (a,b)∈localPairs p tr k ↔ (a.val,b.val)∈tr := by
  classical
  unfold localPairs
  simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,h⟩
    have e := congrArg (fun q : CellPorts p tr k × CellPorts p tr k =>
      (q.1.val,q.2.val)) h
    exact e ▸ List.getElem_mem j.val.isLt
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    let j : Fin tr.length := ⟨i,hi⟩
    have s : (eTag p tr) j = k := by
      unfold eTag
      rw [e]
      exact a.property
    exact ⟨⟨j,s⟩,Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))⟩

variable [Finite D]

omit [Finite D] in
theorem local_comp_one :
    Nat.card (Quotient (comp (localV p tr k) (localPairs p tr k)))=1 := by
  have connected (x y : CellPorts p tr k) :
      (comp (localV p tr k) (localPairs p tr k)).r x y := by
    have lift (a b : CellPorts p tr k) (e : link p tr a.val b.val) :
        link (localV p tr k) (localPairs p tr k) a b := by
      rcases e with e|e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr ((local_mem_iff p tr k a b).mpr e)
    exact Relation.EqvGen.mono lift x y (fiber_connected p tr k x y)
  obtain ⟨d,hd⟩ := Quotient.exists_rep k
  let x : CellPorts p tr k := ⟨d,hd⟩
  let e : Quotient (comp (localV p tr k) (localPairs p tr k)) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => Quotient.mk _ x
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | _ a => exact Quotient.sound (connected x a)
      right_inv := fun _ => Subsingleton.elim _ _ }
  rw [Nat.card_congr e,Nat.card_fin]

#print axioms local_e_count
#print axioms local_mem_iff
#print axioms local_comp_one
end AK3.SSeven.FreeCap.ComponentCensus
