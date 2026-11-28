import AK3TerminalCyclicRow

namespace AK3.Terminal.Cyclic
open AK3.Class31Orbit (fQuot fx)
open AK3.LeadingN (height)
open AK3.RestartExit (degree xY project D3 image_E3 image_D3)
open AK3.WeightedExit.BrittonSpelling (Segment eval cyclicOK)
open AK3.RawCN (COnly NOnly)
open Verify.AtomicSemantics (Move WordState wordRun evalState)
noncomputable section

theorem exhibited_negative (w c : fQuot) (s : List Segment)
    (hw : w⁻¹=c*eval s*c⁻¹) (hs : cyclicOK s=true) (hh : height degree w<0) :
    RowGood degree fx w ↔ Gate (height degree w).natAbs s := by
  have hpos : 0<height degree w⁻¹ := by rw [ht_inv]; omega
  have e := exhibited_positive w⁻¹ c s hw hs hpos
  rw [Affine.row_inv_iff,ht_inv,Int.natAbs_neg] at e
  exact e

/-- For a nonzero row, a cyclic spelling is exhibited for the row itself
or its inverse according to the sign of its x-height. Zero is separate. -/
inductive Exhibit (w : fQuot) where
  | zero (hz : height degree w=0)
  | pos (c : fQuot) (s : List Segment)
      (form : w=c*eval s*c⁻¹) (cyc : cyclicOK s=true) (hp : 0<height degree w)
  | neg (c : fQuot) (s : List Segment)
      (form : w⁻¹=c*eval s*c⁻¹) (cyc : cyclicOK s=true) (hn : height degree w<0)

def Passes {w : fQuot} : Exhibit w → Prop
  | .zero _ => w=1
  | .pos _ s _ _ _ => Gate (height degree w).natAbs s
  | .neg _ s _ _ _ => Gate (height degree w).natAbs s

theorem row_exact {w : fQuot} (e : Exhibit w) :
    RowGood degree fx w ↔ Passes e := by
  cases e with
  | zero hz => exact zero_rowGood w hz
  | pos c s form cyc hp => exact exhibited_positive w c s form cyc hp
  | neg c s form cyc hn => exact exhibited_negative w c s form cyc hn

/-- Complete last-block test on the actual projected word runner, with
exhibited cyclic representatives. No whole-input normalizer is assumed. -/
theorem raw_two_row_exact (p : WordState) (k : ℤ)
    (a : Exhibit (project (evalState p)).1) (b : Exhibit (project (evalState p)).2) :
    (∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧ project (evalState (wordRun (cs++ns) p))=(1,xY k)) ↔
      CoprimeRows degree (project (evalState p)) ∧ Passes a ∧ Passes b := by
  rw [word_projected_exact p k,row_exact a,row_exact b]

theorem literal_exclusion (p : WordState)
    (a : Exhibit (project (evalState p)).1) (b : Exhibit (project (evalState p)).2)
    (failure : ¬ (CoprimeRows degree (project (evalState p)) ∧ Passes a ∧ Passes b))
    (cs ns : List Move) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (cs++ns) p≠AK3.Class31Route.E3 ∧ wordRun (cs++ns) p≠D3 := by
  constructor
  · intro hit
    apply failure ((raw_two_row_exact p 1 a b).1 ⟨cs,ns,hc,hn,?_⟩)
    rw [hit,image_E3]
  · intro hit
    apply failure ((raw_two_row_exact p (-3) a b).1 ⟨cs,ns,hc,hn,?_⟩)
    rw [hit,image_D3]

end
open Lean in
run_cmd do
  for d in [``exhibited_negative,``row_exact,``raw_two_row_exact,``literal_exclusion] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Cyclic
