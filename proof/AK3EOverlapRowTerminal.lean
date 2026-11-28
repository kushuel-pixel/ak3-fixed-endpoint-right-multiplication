import AK3EOverlapArbitraryRow

namespace AK3.ESymbolic.Overlap
open Verify.AtomicSemantics (Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.EUniqueBridge
open AK3.ESignedLoops
open Long
open FreeGroup (invRev IsCyclicallyReduced)

theorem oriented_tape_unique {f z} (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f)) (d : Bool) :
    UniqueStart (graph (Mixed.tape_legal hs hl hr)) (if d then invRev z else z) := by
  cases d
  · exact (Mixed.mixed_bridge_unique hs hm hl hr).1
  · exact (Mixed.mixed_bridge_unique hs hm hl hr).2

theorem exact_overlap_shorter_than_row {f z row common u v rt lt}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (C : (graph (Mixed.tape_legal hs hl hr)).walk u row=some u)
    (red : IsCyclicallyReduced row) (hne : row≠[])
    (distinct : u≠v)
    (L : (graph (Mixed.tape_legal hs hl hr)).walk u common=some lt)
    (R : (graph (Mixed.tape_legal hs hl hr)).walk v common=some rt)
    (aligned : common.take row.length=row.take common.length) :
    common.length < row.length := by
  have nz := List.length_pos_of_mem hm
  rcases cyclic_row_spelling nz C red hne with ⟨_,i,sg,tail,e⟩ | ⟨_,d,p,sg,q,e⟩
  · have U : UniqueStart (graph (Mixed.tape_legal hs hl hr)) (Short.period i sg) := by
      refine ⟨.inl i,⟨.inl i,long_period_closed _ i sg⟩,?_⟩
      rintro r ⟨t,P⟩
      exact ((all_positive_periods _ nz i sg r t).mp P).1
    exact overlap_shorter_for_exhibited_row U distinct L R ⟨[],tail,by simpa using e⟩ aligned
  · exact overlap_shorter_for_exhibited_row (oriented_tape_unique hs hm hl hr d) distinct L R
      ⟨p,Short.period (arrival d) sg++q,by simpa only [List.append_assoc] using e⟩ aligned

theorem exact_crossing_overlap_residual {f z row common rest u v rt lt}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (C : (graph (Mixed.tape_legal hs hl hr)).walk u row=some u)
    (red : IsCyclicallyReduced row) (hne : row≠[])
    (B : HasBridge (Mixed.tape_legal hs hl hr) u row) (distinct : u≠v)
    (L : (graph (Mixed.tape_legal hs hl hr)).walk u common=some lt)
    (R : (graph (Mixed.tape_legal hs hl hr)).walk v common=some rt)
    (E : common++rest=row) :
    ∃ i sg, 0 < rest.length ∧ Factor (Short.period i sg) rest ∧ Opposed rest := by
  rcases cyclic_row_spelling (List.length_pos_of_mem hm) C red hne with no | ⟨_,d,p,sg,q,e⟩
  · exact False.elim (no.1 B)
  · have H := exposed_petal_residual (oriented_tape_unique hs hm hl hr d) distinct L R
        (arrival d) sg (E.trans e)
    exact ⟨arrival d,sg,H⟩

theorem exact_crossing_three_circuits {f z common a b u v lu rv}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (H : (graph (Mixed.tape_legal hs hl hr)).walk u (common++a)=some u)
    (K : (graph (Mixed.tape_legal hs hl hr)).walk v (common++b)=some v)
    (red : IsCyclicallyReduced (common++a)) (hne : common++a≠[]) (hne' : common++b≠[])
    (B : HasBridge (Mixed.tape_legal hs hl hr) u (common++a)) (distinct : u≠v)
    (L : (graph (Mixed.tape_legal hs hl hr)).walk u common=some lu)
    (R : (graph (Mixed.tape_legal hs hl hr)).walk v common=some rv) :
    ∀ σ, ¬Signed σ (common++a) ∧ ¬Signed σ (common++b) ∧ ¬Signed σ (a++invRev b) := by
  obtain ⟨_,_,_,_,opp⟩ := exact_crossing_overlap_residual hs hm hl hr H red hne B distinct L R rfl
  exact three_circuit_labels opp (fun σ signed => actual_long_noSigned _ σ _ _ hne' signed K)

open Lean in
run_cmd do
  for d in [``oriented_tape_unique,``exact_overlap_shorter_than_row,
      ``exact_crossing_overlap_residual,``exact_crossing_three_circuits] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Overlap
