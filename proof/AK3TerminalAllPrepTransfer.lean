import AK3TerminalAllPrepCyclic

namespace AK3.Terminal.Frontier
open AK3.Class31Orbit (fPi fQuot)
open AK3.LeadingN (height)
open AK3.RestartExit (degree project rowsGroup D3 xY)
open AK3.Class31Route (E3)
open AK3.RawCN (NOnly COnly)
open AK3.Terminal.Normalize (Letter normalize signSum normal_height normalize_exact normalized_identity
  anchorEval interp terminalB)
open AK3.WeightedExit.BrittonSpelling (eval)
open Verify.AtomicSemantics (Move WordState wordRun evalState)

def zeroWord (w : List Letter) : Bool :=
  decide ((normalize w).2.2=[] ∧ (normalize w).2.1=0)

theorem zeroWord_exact (w : List Letter) :
    zeroWord w=true ↔ fPi (FreeGroup.mk w)=1 := by
  change decide _=true ↔ _
  rw [decide_eq_true_eq]
  exact (normalized_identity w).symm

/-- First row and second row are signed powers of an explicitly supplied
height-one cyclically reduced generator with more than one stable letter. -/
def verifiesCyclicPair (p : WordState) (g : List Letter) (a b : ℤ) : Bool :=
  let q := (normalize g).2.2
  decide (signSum q=1 ∧ q.length≠1) &&
    zeroWord (p.1++FreeGroup.invRev (wordPow g a)) &&
    zeroWord (p.2++FreeGroup.invRev (wordPow g b))

private theorem cyclicGenerator (w : List Letter)
    (hh : signSum (normalize w).2.2=1) (hl : (normalize w).2.2.length≠1) :
    WideCyclic (fPi (FreeGroup.mk w)) := by
  let q := normalize w
  have hn : q.2.2≠[] := by
    intro e
    rw [show (normalize w).2.2=[] from e] at hh
    contradiction
  refine ⟨(normal_height w).trans hh,?_⟩
  have spec := normalize_exact w
  have z : interp q.2=eval q.2.2 := by unfold interp; rw [spec.2.2 hn,zpow_zero,one_mul]
  exact ⟨anchorEval q.1,q.2.2,spec.1.trans (by rw [z]),spec.2.1,hl⟩

private theorem equalWord (u v : List Letter)
    (h : zeroWord (u++FreeGroup.invRev v)=true) :
    fPi (FreeGroup.mk u)=fPi (FreeGroup.mk v) := by
  have e := (zeroWord_exact _).1 h
  rw [←FreeGroup.mul_mk,←FreeGroup.inv_mk,map_mul,map_inv] at e
  exact mul_inv_eq_one.mp e

theorem cyclicPair_certificate (p : WordState) (g : List Letter) (a b : ℤ)
    (ok : verifiesCyclicPair p g a b=true) :
    WideCyclic (fPi (FreeGroup.mk g)) ∧
    rowsGroup (project (evalState p))≤Subgroup.closure {fPi (FreeGroup.mk g)} := by
  unfold verifiesCyclicPair at ok
  obtain ⟨ab,hb⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hw,ha⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨hh,hl⟩ := of_decide_eq_true hw
  refine ⟨cyclicGenerator g hh hl,?_⟩
  apply group_le_cyclic _ a b
  · exact (equalWord _ _ ha).trans (wordPow_exact _ _)
  · exact (equalWord _ _ hb).trans (wordPow_exact _ _)

theorem certified_pair_gate (p : WordState) (g : List Letter) (a b : ℤ)
    (ok : verifiesCyclicPair p g a b=true) (pre : List Move) (hp : NOnly pre) :
    terminalB (wordRun pre p)=false := by
  have h := cyclicPair_certificate p g a b ok
  exact cyclic_gate p _ h.1 h.2 pre hp

theorem certified_pair_no_literal (p : WordState) (g : List Letter) (a b : ℤ)
    (ok : verifiesCyclicPair p g a b=true) (pre cs ns : List Move)
    (hp : NOnly pre) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (pre++(cs++ns)) p≠E3 ∧ wordRun (pre++(cs++ns)) p≠D3 :=
  prep_reject_literal p pre cs ns (certified_pair_gate p g a b ok pre hp) hc hn

theorem certified_pair_no_projected (p : WordState) (g : List Letter) (a b : ℤ)
    (ok : verifiesCyclicPair p g a b=true) (pre : List Move) (hp : NOnly pre) (k : ℤ) :
    ¬ ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (pre++(cs++ns)) p))=(1,xY k) :=
  prep_reject_projected p pre k (certified_pair_gate p g a b ok pre hp)

open Lean in
run_cmd do
  for d in [``zeroWord_exact,``cyclicPair_certificate,``certified_pair_gate,
      ``certified_pair_no_literal,``certified_pair_no_projected] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Terminal.Frontier
