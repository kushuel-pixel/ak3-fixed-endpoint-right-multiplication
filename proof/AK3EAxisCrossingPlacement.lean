import AK3EAxisAlignedEnvelope

namespace AK3.ESymbolic.Axis
open AK3.Terminal.SPSM.E3Graph
open FreeGroup (mk reduceCyclically)

theorem pair_swap {a b : Verify.F} (P : AcceptedPair a b) : AcceptedPair b a := by
  obtain ⟨Z,G,v,c,H,A,B⟩ := P
  exact ⟨Z,G,v,c,H,B,A⟩

theorem crossing_either_pair {f z} (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (U V : CyclicRead (Long.graph (Mixed.tape_legal hs hl hr))) (ne : U.vertex≠V.vertex)
    (crosses : Overlap.HasBridge (Mixed.tape_legal hs hl hr) U.vertex U.word ∨
      Overlap.HasBridge (Mixed.tape_legal hs hl hr) V.vertex V.word) :
    AcceptedPair U.value V.value := by
  rcases crosses with c | c
  · exact distinct_crossing_pair hs hm hl hr U V ne c
  · exact pair_swap (distinct_crossing_pair hs hm hl hr V U (Ne.symm ne) c)

/-- No restriction on either ambient conjugator when an actual cyclic
core of one of the two rows crosses the fixed first bridge. -/
theorem independent_if_cyclic_core_crosses {f z} (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    {u : Long.V} {x y : Verify.F}
    (hx : x∈loops (Long.graph (Mixed.tape_legal hs hl hr)) u)
    (hy : y∈loops (Long.graph (Mixed.tape_legal hs hl hr)) u) (xn : x≠1) (yn : y≠1)
    (crosses : ∀ (A B : CyclicRead (Long.graph (Mixed.tape_legal hs hl hr))),
      A.word=reduceCyclically x.toWord → B.word=reduceCyclically y.toWord →
      Overlap.HasBridge (Mixed.tape_legal hs hl hr) A.vertex A.word ∨
      Overlap.HasBridge (Mixed.tape_legal hs hl hr) B.vertex B.word)
    (s t : Verify.F) : AcceptedPair (conjugate s x) (conjugate t y) := by
  apply reduce_independent_conjugations (Overlap.actual_long_noSigned (Mixed.tape_legal hs hl hr))
    hx hy xn yn _ s t
  intro A B A' B' aw bw Arot Brot ne
  apply crossing_either_pair hs hm hl hr A' B' ne
  rcases crosses A B aw bw with C | C
  · exact Or.inl (sameVisits_bridge Arot C)
  · exact Or.inr (sameVisits_bridge Brot C)

open Lean in
run_cmd do
  for d in [``pair_swap,``crossing_either_pair,``independent_if_cyclic_core_crosses] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
