import EndpointParity
import EndpointReplay

namespace AK3.SSeven.Endpoint
open Verify.AtomicSemantics FreeGroup
set_option maxRecDepth 16000

theorem fixed_not_signed : ¬ Signed fC (commonMap (mk aWord)) := by
  rintro (h | h)
  · obtain ⟨c,h⟩ := isConj_iff.mp h
    exact FreeCap.RawChart.common_nonconjugate_by_curvature c h
  · have H := isConj_iff_eq.mp (commonY.map_isConj h)
    rw [_root_.map_inv commonY] at H
    have K := congrArg Multiplicative.toAdd H
    change ey (mk aWord) = -ey (mk fWord) at K
    rw [ey_a,ey_f] at K
    omega

/-- For these exact ordered endpoints, no length or conjugation restriction
is imposed on the legal input tape. The counts are only right multiplications. -/
theorem fixed_endpoint_counts (ms : List Move)
    (H : groupRun ms (mk fWord,mk rWord) = (mk aWord,mk bWord)) :
    2 ≤ aCount ms ∧ 3 ≤ bCount ms ∧ Even (aCount ms+bCount ms) ∧
      6 ≤ aCount ms+bCount ms := by
  have A := first_two fixed_not_signed ms H
  have B := second_three fixed_not_signed ms H
  have E := even_count ms H
  refine ⟨A,B,E,?_⟩
  obtain ⟨k,h⟩ := E
  omega

theorem fixed_endpoint_word_counts (ms : List Move)
    (H : wordRun ms (fWord,rWord) = inputPair) :
    2 ≤ aCount ms ∧ 3 ≤ bCount ms ∧ Even (aCount ms+bCount ms) ∧
      6 ≤ aCount ms+bCount ms := by
  apply fixed_endpoint_counts ms
  have R := eval_wordRun ms (fWord,rWord)
  exact R.symm.trans (congrArg evalState H)

end AK3.SSeven.Endpoint

open Lean AK3.SSeven AK3.SSeven.Endpoint in
run_cmd do
  for n in [``literal_route_and_obstruction, ``fixed_endpoint_counts, ``fixed_endpoint_word_counts] do
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms in {n}: {ax}"

#print axioms AK3.SSeven.Endpoint.fixed_endpoint_counts
#print axioms AK3.SSeven.Endpoint.fixed_endpoint_word_counts
