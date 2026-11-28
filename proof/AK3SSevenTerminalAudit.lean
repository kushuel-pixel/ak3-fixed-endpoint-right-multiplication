import AK3SSevenEuler
import AK3SSevenReplayAll

namespace AK3.SSeven
open Verify.AtomicSemantics
open FreeGroup (mk)
set_option maxRecDepth 16000

/-- The conditionally excluded row is the literal first row of the
original 62-step reverse execution, not an independently chosen spelling. -/
theorem raw_replayed_nonconjugate_of_yQ (H : yQ≠1) :
    ∀ c : Common,
    c*commonMap (mk (wordRun backwardMoves targetPair).1)*c⁻¹ ≠
      commonMap (mk targetPair.1) := by
  intro c
  have A : (wordRun backwardMoves targetPair).1=aWord :=
    congrArg (fun p : WordState => p.1) backward_exact
  have K := congrArg (fun w : Word => c*commonMap (mk w)*c⁻¹) A
  exact fun problem => common_nonconjugate_of_yQ H c (K.symm.trans problem)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut log := ""
  for n in [``fixed_route_size,``exact_inverse,``last_first_repr,``last_second_repr,
      ``last_aWord,``last_bWord,``hot_rev61,``hot_fwd61,``backward_exact,``forward_exact,
      ``f_fixed_zero,``A_no_fix,``fix_from_conj,``actual_a,
      ``original_common_nonconjugate,``yQ5,``uQ5,``qf_relators,
      ``common_nonconjugate_of_yQ,``raw_replayed_nonconjugate_of_yQ,
      ``Curvature.no_spherical_weights,``Curvature.at_least_six_bound,
      ``Curvature.face_sums_checked,``Curvature.reported_small_bounds_admissible] do
    let some t := env.find? n | throwError m!"Missing {n}"
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
    let r ← liftTermElabM do
      withOptions (fun o=>o.setBool `pp.fullNames true) do return toString (← Meta.ppExpr t.type)
    log := log ++ toString n ++ " :\n" ++ r ++ "\nAxioms: " ++ toString ax ++ "\n\n"
  liftIO <| IO.FS.writeFile "TERMINAL_TYPES_AND_AXIOMS.txt" log
end AK3.SSeven
