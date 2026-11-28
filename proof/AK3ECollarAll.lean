import AK3ECollarTransport
namespace AK3.ESymbolic.Long
open Verify.AtomicSemantics (Letter Word)
open AK3.Terminal.SPSM.E3Graph

theorem period_bridge_bound {f n L u v}
    (hL : Legal f n L) (i : Short.PetalStart) (sg : Bool) (p b q : Word)
    (h : Short.period i sg=p++b++q) (W : Walk (AnyBridge n L) u b v) :
    NoBack b ∧ b.length ≤ 7 := by
  have r := noBack_factor p b q (h ▸ period_noBack i sg)
  refine ⟨r,?_⟩
  by_cases he : b=[]
  · simp [he]
  · obtain ⟨d,H⟩ := bridge_nonempty_uniform W r he
    exact Short.oriented_period_factor_length_le_seven f i sg d p b q h (bridge_letters hL H)

theorem period_read_embeds {f n L u v}
    (hL : Legal f n L) (hn : 8 ≤ n) (i : Short.PetalStart) (sg : Bool)
    (h : (graph hL).walk u (Short.period i sg)=some v) :
    ∃ s, Supported n s u ∧ Supported n s v ∧
      (Short.shortGraph f 7 (tape f n L s)).walk
        (point (offset n s) u) (Short.period i sg)=some (point (offset n s) v) := by
  obtain ⟨a,b,c,p,q,eq,_,ha,hb,hc⟩ := period_decompose hL (by omega) i sg (asWalk hL h)
  have eqA : Short.period i sg=[]++a++(b++c) := by simpa [List.append_assoc] using eq
  have eqC : Short.period i sg=(a++b)++c++[] := by simpa using eq
  obtain ⟨ra,ba⟩ := period_bridge_bound hL i sg [] a (b++c) eqA ha
  obtain ⟨rc,bc⟩ := period_bridge_bound hL i sg (a++b) c [] eqC hc
  obtain ⟨su,_,pa⟩ := bridge_segment_in_collar hL hn ha ra ba (Or.inr rfl)
  obtain ⟨_,sv,pc⟩ := bridge_segment_in_collar hL hn hc rc bc (Or.inl rfl)
  have side := petal_walk_side hb p q rfl rfl
  rw [←side] at sv pc
  refine ⟨pside p,su,sv,?_⟩
  let T := tape f n L (pside p)
  let G := Short.shortGraph f 7 T
  have pb := walk_map G (point (offset n (pside p))) (petal_edge_map f T _) hb
  rw [eq]
  exact walk_join G (walk_join G pa pb) pc

theorem long_all_periods {f n L} (hL : Legal f n L) (hn : 8 ≤ n)
    (i : Short.PetalStart) (sg : Bool) (u v : V) :
    (graph hL).walk u (Short.period i sg)=some v ↔ u=.inl i ∧ v=.inl i := by
  constructor
  · intro h
    obtain ⟨s,hu,_,hs⟩ := period_read_embeds hL hn i sg h
    obtain ⟨closed,source,_,only⟩ := Short.short_all_periods f 7 (tape f n L s) i sg
    have hu' := only _ ⟨_,hs⟩
    have root := only _ ⟨_,closed⟩
    have e : point (offset n s) u=Short.cycleVertex i := hu'.trans root.symm
    obtain rfl := point_reflects_petal hn s i hu e
    rw [long_period_closed hL i sg] at h
    exact ⟨rfl,(Option.some.inj h).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact long_period_closed hL i sg

open Lean in
run_cmd do
  for d in [``period_read_embeds,``long_all_periods] do
    unless (← Lean.collectAxioms d).all (fun a => [``propext, ``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Long
