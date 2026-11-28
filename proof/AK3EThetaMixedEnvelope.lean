import AK3EThetaNoSigned

namespace AK3.ESymbolic.Theta
open Verify.AtomicSemantics (Word)
open AK3.Terminal.SPSM.E3Graph
open AK3.ESignedLoops (Signed NoSignedLoops signed_cyclic_conjugate_forbidden)
open FreeGroup (invRev mk IsCyclicallyReduced)
open AK3.ESymbolic.Long (V)

def selected (p a b : Word) : Wires := fun k =>
  if k=0 then p else if k=1 then invRev a else invRev b

theorem collapse_circulations {p a b : Word}
    (H : ∀ σ, ¬Signed σ (p++a) ∧ ¬Signed σ (p++b) ∧ ¬Signed σ (a++invRev b)) :
    NoCirculation (selected p a b) := by
  have hA : ∀ σ, ¬ Signed σ (p++a) := fun σ => (H σ).1
  have hB : ∀ σ, ¬ Signed σ (p++b) := fun σ => (H σ).2.1
  have hAB : ∀ σ, ¬ Signed σ (a++invRev b) := fun σ => (H σ).2.2
  intro σ i j ne
  fin_cases i <;> fin_cases j
  · exact False.elim (ne rfl)
  · simpa [selected] using hA σ
  · simpa [selected] using hB σ
  · simpa [selected,FreeGroup.invRev_append] using Overlap.not_signed_inverse hA σ
  · exact False.elim (ne rfl)
  · have rot : ∀ σ, ¬ Signed σ (invRev b++a) := Overlap.not_signed_rotation hAB
    simpa [selected,FreeGroup.invRev_append] using Overlap.not_signed_inverse rot σ
  · simpa [selected,FreeGroup.invRev_append] using Overlap.not_signed_inverse hB σ
  · simpa [selected] using Overlap.not_signed_rotation hAB σ
  · exact False.elim (ne rfl)

theorem read_first {p a b} (D : Admissible (selected p a b)) :
    (graph D).walk (.inl false) (p++a)=some (.inl false) := by
  have h0 := arm_read D 0
  have h1 := walk_inv (graph D) (arm_read D 1)
  simp [selected] at h0 h1
  exact walk_join _ h0 h1

theorem read_second {p a b} (D : Admissible (selected p a b)) :
    (graph D).walk (.inl false) (p++b)=some (.inl false) := by
  have h0 := arm_read D 0
  have h1 := walk_inv (graph D) (arm_read D 2)
  simp [selected] at h0 h1
  exact walk_join _ h0 h1

def spliceRows (p a b : Word) : Subgroup Verify.F :=
  Subgroup.closure {mk (p++a),mk (p++b)}

theorem spliceRows_into_loops {p a b} (D : Admissible (selected p a b)) :
    spliceRows p a b ≤ loops (graph D) (.inl false) := by
  apply (Subgroup.closure_le _).2
  intro g hg
  have e : g=mk (p++a) ∨ g=mk (p++b) := hg
  rcases e with rfl | rfl
  · exact raw_loop _ (read_first D)
  · exact raw_loop _ (read_second D)

theorem envelope_contains_no_signed_conjugate {p a b}
    (D : Admissible (selected p a b))
    (circuits : ∀ σ, ¬Signed σ (p++a) ∧ ¬Signed σ (p++b) ∧ ¬Signed σ (a++invRev b))
    {g c : Verify.F} (M : g∈spliceRows p a b)
    (w : Word) (hn : w≠[]) {σ : Signs} (sg : Signed σ w) :
    (mk w : Verify.F) ≠ c*g*c⁻¹ :=
  signed_cyclic_conjugate_forbidden (graph D)
    (noSigned_of_noCirculation D (collapse_circulations circuits)) (spliceRows_into_loops D M) hn sg

theorem actual_mixed_splice_no_signed {f z p a b u v u' v'}
    (hs : Mixed.Signed f z) (hm : Mixed.other f∈z)
    (hl : z.head?=some (Mixed.main f)) (hr : z.getLast?=some (Mixed.main f))
    (left : (Long.graph (Mixed.tape_legal hs hl hr)).walk u (p++a)=some u)
    (right : (Long.graph (Mixed.tape_legal hs hl hr)).walk v (p++b)=some v)
    (red : IsCyclicallyReduced (p++a)) (ne : p++a≠[]) (ne' : p++b≠[])
    (B : Overlap.HasBridge (Mixed.tape_legal hs hl hr) u (p++a)) (distinct : u≠v)
    (P : (Long.graph (Mixed.tape_legal hs hl hr)).walk u p=some u')
    (Q : (Long.graph (Mixed.tape_legal hs hl hr)).walk v p=some v')
    (D : Admissible (selected p a b))
    {g c : Verify.F} (M : g∈spliceRows p a b) (w : Word) (hn : w≠[]) {σ : Signs} (sg : Signed σ w) :
    (mk w : Verify.F) ≠ c*g*c⁻¹ := by
  exact envelope_contains_no_signed_conjugate D
    (Overlap.exact_crossing_three_circuits hs hm hl hr left right red ne ne' B distinct P Q) M w hn sg

open Lean in
run_cmd do
  for d in [``collapse_circulations,``read_first,``read_second,``spliceRows_into_loops,
      ``envelope_contains_no_signed_conjugate,``actual_mixed_splice_no_signed] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Theta
