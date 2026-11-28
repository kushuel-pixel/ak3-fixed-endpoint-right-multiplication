import SixCatalogue
import MoveForcingSynthesis
import PairedAAExact
import SeparatedAAExact
import Lean.Util.CollectAxioms

namespace AK3.SSeven.Endpoint.SubSynthesis
open Verify.AtomicSemantics FreeGroup AK3.SSeven
open AK3.SSeven.Endpoint.AlternatingCenter
set_option maxRecDepth 16000

theorem row_eq (ms : List Move) : rowSchedule ms = AK3.SSeven.Endpoint.schedule ms := by
  have h : row = AK3.SSeven.Endpoint.row := by
    funext m
    cases m <;> rfl
  simp only [rowSchedule, AK3.SSeven.Endpoint.schedule, h]

theorem alternating_row_eq (ms : List Move) : rowSchedule ms = multiplicationSchedule ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      cases m <;> first
        | exact ih
        | exact congrArg (List.cons true) ih
        | exact congrArg (List.cons false) ih

theorem covered_of_catalogue {s : List Bool} (h : s ∈ sixCandidates) : s ∈ covered := by
  simp only [sixCandidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel

theorem excluded_not_on_path {ms : List Move}
    (run : wordRun ms (fWord,rWord) = inputPair) : rowSchedule ms ∉ excluded := by
  have rwRun : wordRun ms AK3.Class31Route.S = inputPair := by rw [exact_seed.1]; exact run
  rw [alternating_row_eq]
  intro h
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h
  · exact SeparatedAAExact.no_abbabb_word ms h rwRun
  · exact PairedAAExact.no_baabbb_word ms h rwRun
  · exact SeparatedAAExact.no_babbab_word ms h rwRun
  · exact PairedAAExact.no_bbaabb_word ms h rwRun
  · exact SeparatedAAExact.no_bbabba_word ms h rwRun
  · exact PairedAAExact.no_bbbaab_word ms h rwRun

theorem fixed_endpoint_alternating_or_eight_of_nonconjugate
    (signed_sep : ¬ Signed fC (commonMap (mk aWord))) (ms : List Move)
    (run : wordRun ms (fWord,rWord) = inputPair) :
    ((aCount ms = 3 ∧ bCount ms = 3 ∧ aCount ms + bCount ms = 6 ∧
      rowSchedule ms ∈ alternating) ∨ 8 ≤ aCount ms + bCount ms) := by
  have group_run : groupRun ms fixedStart = fixedEnd :=
    (eval_wordRun ms (fWord,rWord)).symm.trans (congrArg evalState run)
  have cov (count : aCount ms + bCount ms = 6) : rowSchedule ms ∈ covered := by
    rw [row_eq]
    exact covered_of_catalogue (exact_six_necessary signed_sep ms group_run count)
  exact (consolidated group_run signed_sep cov (excluded_not_on_path run)).2.2.2

open Lean in
run_cmd do
  for n in [``excluded_not_on_path, ``fixed_endpoint_alternating_or_eight_of_nonconjugate] do
    let a ← Lean.collectAxioms n
    unless a.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "Unexpected axioms {a}"

#print axioms excluded_not_on_path
#print axioms fixed_endpoint_alternating_or_eight_of_nonconjugate
end AK3.SSeven.Endpoint.SubSynthesis
