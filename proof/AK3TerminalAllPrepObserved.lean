import AK3TerminalAllPrepTransfer
import AK3RestartObserved6672

namespace AK3.Terminal.Frontier
open AK3.Class31Route (S E3)
open AK3.RestartExit (D3 project xY)
open AK3.RestartStep13 (prefix13 prefix13_word restartPair)
open AK3.RestartKnownBlock (row39 nielsen14to26 conjugate27to37 then38to39 exact_rows)
open AK3.RestartObserved (row66 row72 prefix66 prefix72 rows_40to72)
open AK3.Terminal.Normalize (normalize signSum terminalB)
open AK3.RawCN (NOnly COnly)
open Verify.AtomicSemantics (WordState Move wordRun evalState moveId)

private theorem wordRun_append (a b : List Move) (p : WordState) :
    wordRun (a++b) p=wordRun b (wordRun a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons m a ih => exact ih _

inductive ObservedCut where
  | step13 | step39 | step66 | step72

def observedPrefix39 : List Move :=
  prefix13 ++ nielsen14to26 ++ conjugate27to37 ++ then38to39

def observedPrefix : ObservedCut → List Move
  | .step13 => prefix13
  | .step39 => observedPrefix39
  | .step66 => prefix66
  | .step72 => prefix72

def observedPair : ObservedCut → WordState
  | .step13 => restartPair
  | .step39 => row39
  | .step66 => row66
  | .step72 => row72

def originalStep : ObservedCut → ℕ
  | .step13 => 13
  | .step39 => 39
  | .step66 => 66
  | .step72 => 72

theorem observed_step_count (i : ObservedCut) : (observedPrefix i).length=originalStep i := by
  cases i <;> rfl

theorem observed_word (i : ObservedCut) : wordRun (observedPrefix i) S=observedPair i := by
  have h39 : wordRun observedPrefix39 S=row39 := by
    rw [observedPrefix39,wordRun_append,wordRun_append,wordRun_append,prefix13_word,
      exact_rows.1,exact_rows.2.1,exact_rows.2.2]
  have h66 : wordRun prefix66 S=row66 := by
    rw [prefix66,wordRun_append,show prefix13 ++ nielsen14to26 ++ conjugate27to37 ++ then38to39=observedPrefix39 from rfl,
      h39,rows_40to72.1]
  have h72 : wordRun prefix72 S=row72 := by
    rw [prefix72,wordRun_append,h66,rows_40to72.2]
  cases i
  · exact prefix13_word
  · exact h39
  · exact h66
  · exact h72

theorem observed_cyclic_length (i : ObservedCut) :
    ((normalize (observedPair i).2).2.2).length=3 ∧
      signSum (normalize (observedPair i).2).2.2=1 := by
  cases i <;> decide +kernel

theorem observed_cert (i : ObservedCut) : verifiesCyclicPair (observedPair i) (observedPair i).2 0 1=true := by
  cases i <;> decide +kernel

/-- Refuse a one-stable-letter generator, a wrong advertised exponent, and a
false claim that the projection-trivial first row equals the live generator. -/
theorem transfer_controls :
    verifiesCyclicPair (([],[Verify.ReducedWords.xLetter]):WordState) [Verify.ReducedWords.xLetter] 0 1=false ∧
    verifiesCyclicPair (observedPair .step13) (observedPair .step13).2 0 (-1)=false ∧
    verifiesCyclicPair (observedPair .step39) (observedPair .step39).2 1 1=false ∧
    terminalB (([],[Verify.ReducedWords.xLetter]):WordState)=true := by
  decide +kernel

theorem observed_prefix_gate (i : ObservedCut) (pre : List Move) (hp : NOnly pre) :
    terminalB (wordRun pre (wordRun (observedPrefix i) S))=false := by
  rw [observed_word]
  exact certified_pair_gate _ _ _ _ (observed_cert i) pre hp

theorem observed_prefix_no_literal (i : ObservedCut) (pre cs ns : List Move)
    (hp : NOnly pre) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (observedPrefix i++(pre++(cs++ns))) S≠E3 ∧
    wordRun (observedPrefix i++(pre++(cs++ns))) S≠D3 := by
  rw [wordRun_append,observed_word]
  exact certified_pair_no_literal _ _ _ _ (observed_cert i) pre cs ns hp hc hn

theorem observed_prefix_no_projected (i : ObservedCut) (pre : List Move) (hp : NOnly pre) (k : ℤ) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (observedPrefix i++(pre++(cs++ns))) S))=(1,xY k) := by
  simpa only [wordRun_append,observed_word] using
    certified_pair_no_projected _ _ _ _ (observed_cert i) pre hp k

open Lean in
run_cmd do
  for d in [``observed_step_count,``observed_word,``observed_cyclic_length,``observed_cert,
      ``transfer_controls,``observed_prefix_gate,``observed_prefix_no_literal,``observed_prefix_no_projected] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Terminal.Frontier
