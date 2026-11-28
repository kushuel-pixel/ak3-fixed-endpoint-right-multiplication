import AK3TerminalNormalRow
import AK3TerminalCyclicGCD

namespace AK3.Terminal.Normalize
open AK3.Class31Orbit (fx)
open AK3.RestartExit (degree xY project image_E3 image_D3 D3)
open AK3.RawCN (COnly NOnly)
open Verify.AtomicSemantics (Move WordState wordRun evalState)

def terminalB (p : WordState) : Bool :=
  let a := (signSum (normalize p.1).2.2).natAbs
  let b := (signSum (normalize p.2).2.2).natAbs
  decide (Nat.gcd a b=1) && rowB p.1 && rowB p.2

theorem rowsB_exact (p : WordState) :
    terminalB p=true ↔ CoprimeRows degree (project (evalState p)) ∧
      RowGood degree fx (project (evalState p)).1 ∧ RowGood degree fx (project (evalState p)).2 := by
  simp only [terminalB,Bool.and_eq_true_iff,decide_eq_true_eq,rowB_spec]
  rw [←normal_height,←normal_height]
  exact and_assoc

/-- Complete executable last-block test on any literal pair, in the BS
quotient and using the original independent conjugation / six Nielsen IDs. -/
theorem terminalB_exact (p : WordState) (k : ℤ) :
    terminalB p=true ↔
    ∃ cs ns : List Move, COnly cs ∧ NOnly ns ∧
      project (evalState (wordRun (cs++ns) p))=(1,xY k) :=
  (rowsB_exact p).trans (word_projected_exact p k).symm

theorem literal_failure (p : WordState) (h : terminalB p=false)
    (cs ns : List Move) (hc : COnly cs) (hn : NOnly ns) :
    wordRun (cs++ns) p≠AK3.Class31Route.E3 ∧ wordRun (cs++ns) p≠D3 := by
  constructor
  · intro hit
    have hh := (terminalB_exact p 1).2 ⟨cs,ns,hc,hn,by rw [hit,image_E3]⟩
    rw [h] at hh
    contradiction
  · intro hit
    have hh := (terminalB_exact p (-3)).2 ⟨cs,ns,hc,hn,by rw [hit,image_D3]⟩
    rw [h] at hh
    contradiction

theorem from_S_rows (pre : List Move) :
    terminalB (wordRun pre AK3.Class31Route.S)=true ↔
      rowB (wordRun pre AK3.Class31Route.S).1=true ∧
      rowB (wordRun pre AK3.Class31Route.S).2=true := by
  rw [rowsB_exact,rowB_spec,rowB_spec]
  exact and_iff_right (Cyclic.gcd_from_S pre)

private def x : Letter := (0,true)
private def X : Letter := (0,false)
private def y : Letter := (1,true)
private def Y : Letter := (1,false)

theorem row_controls :
    rowB []=true ∧ rowB [x]=true ∧ rowB [X]=true ∧
    rowB [y]=false ∧ rowB [x,x,y,X,X]=false ∧
    rowB [x,y,X,Y]=false ∧ rowB [x,x,y]=false ∧ rowB [Y,X,X]=false ∧
    rowB [x,x,Y,Y,Y,Y,Y,X]=true := by decide +kernel

theorem pair_controls :
    terminalB ([],[x,y])=true ∧ terminalB ([x,x],[x,x,x])=true ∧
    terminalB ([x,x],[x,x])=false ∧ terminalB ([y],[x])=false := by decide +kernel

open Lean in
run_cmd do
  for d in [``rowsB_exact,``terminalB_exact,``literal_failure,``from_S_rows,``row_controls,``pair_controls] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Normalize
