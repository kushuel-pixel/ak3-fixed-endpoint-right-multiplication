import AK3TerminalSPSMRowsW0
import AK3TerminalSPSMRowsW27
import AK3TerminalSPSMRowsW54
import AK3TerminalSPSMRowsW81

namespace AK3.Terminal.SPSM
open AK3.Class31Route (S)
open AK3.Class31Orbit (fQuot fPi)
open AK3.WeightedExit (r)
open AK3.RestartExit (degree project)
open AK3.LeadingN (height height_conj)
open AK3.Terminal.Normalize (Letter normalize signSum normal_height terminalB)
open AK3.Terminal.Frontier (spellShort zeroWord zeroWord_exact verifiesCyclicPair wordPow wordPow_exact)
open AK3.SeedTransfer (Seed)
open Verify.AtomicSemantics (WordState evalState)

theorem row_exact (i : ℕ) (h : i≤108) : rawCut i=row i := by
  apply row_exact_from _ i h
  intro j hj
  by_cases x : j<27
  · exact window_rows _ _ _ rowsW0 (by omega) (by omega)
  by_cases x' : j<54
  · exact window_rows _ _ _ rowsW27 (by omega) (by omega)
  by_cases y : j<81
  · exact window_rows _ _ _ rowsW54 (by omega) (by omega)
  · exact window_rows _ _ _ rowsW81 (by omega) (by omega)

def tracked (i : ℕ) : String×ℤ×ℤ := trackedRecords[i]?.getD ("",0,0)

def gaugeWord (g : String) : List Letter := spellShort g++(S.2++FreeGroup.invRev (spellShort g))

noncomputable def gImage (g : String) : fQuot := fPi (FreeGroup.mk (spellShort g))

theorem gword_eval (g : String) :
    fPi (FreeGroup.mk (gaugeWord g))=gImage g*r*(gImage g)⁻¹ := by
  unfold gaugeWord gImage
  rw [←FreeGroup.mul_mk,←FreeGroup.mul_mk,←FreeGroup.inv_mk,map_mul,map_mul,map_inv,mul_assoc]
  rfl

def powerCheck (i : ℕ) : Bool :=
  let t := tracked i
  verifiesCyclicPair (row i) (gaugeWord t.1) t.2.1 t.2.2

def gaugeCheck (p : ℕ×String) : Bool := verifiesCyclicPair (row p.1) (gaugeWord p.2) 0 1

private theorem equal_of_zero (u v : List Letter)
    (h : zeroWord (u++FreeGroup.invRev v)=true) :
    fPi (FreeGroup.mk u)=fPi (FreeGroup.mk v) := by
  have e := (zeroWord_exact _).1 h
  rw [←FreeGroup.mul_mk,←FreeGroup.inv_mk,map_mul,map_inv] at e
  exact mul_inv_eq_one.mp e

theorem exact_powers_of_check (p : WordState) (g : String) (a b : ℤ)
    (ok : verifiesCyclicPair p (gaugeWord g) a b=true) :
    project (evalState p)=((gImage g*r*(gImage g)⁻¹)^a,(gImage g*r*(gImage g)⁻¹)^b) := by
  unfold verifiesCyclicPair at ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,first⟩ := Bool.and_eq_true_iff.mp left
  have ea := (equal_of_zero _ _ first).trans (wordPow_exact _ _)
  have eb := (equal_of_zero _ _ right).trans (wordPow_exact _ _)
  rw [gword_eval] at ea eb
  exact Prod.ext ea eb

theorem gauge_sound {i : ℕ} {g : String} (h : gaugeCheck (i,g)=true) :
    Seed (row i) (gImage g) := by
  have e := exact_powers_of_check (row i) g 0 1 h
  simpa only [Seed,zpow_zero,zpow_one] using e

def necessarySeed (i : ℕ) : Bool :=
  zeroWord (row i).1 && decide (signSum (normalize (row i).2).2.2=1)

theorem r_height : height degree r=1 := by
  change height degree (fPi (FreeGroup.mk S.2))=1
  rw [normal_height]
  decide +kernel

theorem necessary_seed {i : ℕ} {g : fQuot} (h : Seed (row i) g) : necessarySeed i=true := by
  have e : project (evalState (row i))=(1,g*r*g⁻¹) := h
  have a : fPi (FreeGroup.mk (row i).1)=1 := congrArg Prod.fst e
  have b : fPi (FreeGroup.mk (row i).2)=g*r*g⁻¹ := congrArg Prod.snd e
  unfold necessarySeed
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(zeroWord_exact _).2 a,decide_eq_true ?_⟩
  rw [←normal_height,b,height_conj,r_height]

open Lean in
run_cmd do
  for d in [``row_exact,``exact_powers_of_check,``gauge_sound,``necessary_seed] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Terminal.SPSM
