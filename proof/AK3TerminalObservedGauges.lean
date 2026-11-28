import AK3TerminalObservedSeed
import AK3TerminalAllPrepObserved

namespace AK3.SeedTransfer
open AK3.Class31Orbit (fQuot fPi)
open AK3.Terminal.Frontier (ObservedCut observedPair observedPrefix observed_word zeroWord zeroWord_exact spellShort)
open AK3.Terminal.Normalize (Letter)
open AK3.Class31Route (S)
open AK3.RestartExit (project)
open AK3.WeightedExit (r)
open Verify.AtomicSemantics (evalState wordRun Move)
noncomputable section

def gaugeSpelling : ObservedCut → List Letter
  | .step13 => spellShort "yy"
  | .step39 => spellShort "yyyXY"
  | .step66 => spellShort "yyxYXYYYY"
  | .step72 => spellShort "XYYYY"

def observedGauge (i : ObservedCut) : fQuot := fPi (FreeGroup.mk (gaugeSpelling i))

def conjugateSeedWord (i : ObservedCut) : List Letter :=
  gaugeSpelling i ++ (S.2 ++ FreeGroup.invRev (gaugeSpelling i))

def seedCheck (i : ObservedCut) : Bool :=
  zeroWord (observedPair i).1 &&
    zeroWord ((observedPair i).2 ++ FreeGroup.invRev (conjugateSeedWord i))

theorem seed_checks (i : ObservedCut) : seedCheck i=true := by
  cases i <;> decide +kernel

private theorem spelled_second (i : ObservedCut) :
    fPi (FreeGroup.mk (conjugateSeedWord i))=observedGauge i*r*(observedGauge i)⁻¹ := by
  unfold conjugateSeedWord observedGauge
  rw [←FreeGroup.mul_mk,←FreeGroup.mul_mk,←FreeGroup.inv_mk,map_mul,map_mul,map_inv,mul_assoc]
  rfl

theorem observed_seed (i : ObservedCut) : Seed (observedPair i) (observedGauge i) := by
  have h := Bool.and_eq_true_iff.mp (seed_checks i)
  apply Prod.ext
  · exact (zeroWord_exact _).1 h.1
  · have eq := (zeroWord_exact _).1 h.2
    rw [←FreeGroup.mul_mk,←FreeGroup.inv_mk,map_mul,map_inv,spelled_second] at eq
    exact mul_inv_eq_one.mp eq

theorem observed_prefix_seed (i : ObservedCut) : Seed (wordRun (observedPrefix i) S) (observedGauge i) := by
  rw [observed_word]
  exact observed_seed i

theorem gauge13_regression : observedGauge .step13=AK3.P13.seedGauge := by
  have h : FreeGroup.mk (gaugeSpelling .step13)=Verify.y^(2:ℕ) := by decide +kernel
  rw [observedGauge,h,map_pow,AK3.P13.seedGauge]
  rfl

theorem offsets13_regression (i : ℤ) (c₁ c₂ : List Move) :
    relative (observedGauge .step13) c₁=AK3.P13.relative c₁ ∧
      secondDifference (observedGauge .step13) i c₁ c₂=AK3.P13.secondDifference i c₁ c₂ := by
  rw [gauge13_regression]
  exact ⟨rfl,rfl⟩

end
open Lean in
run_cmd do
  for d in [``seed_checks,``observed_seed,``observed_prefix_seed,``gauge13_regression,``offsets13_regression] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.SeedTransfer
