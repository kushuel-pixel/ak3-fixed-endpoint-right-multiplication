import AK3TerminalPrepBase

namespace AK3.Terminal.Frontier
open AK3.Terminal.Normalize (interior interior_exact interp terminalB rowsB_exact Letter)
open AK3.RawCN (NOnly n_run basisOf)
open AK3.RestartExit (project project_basis_run)
open AK3.Class31Orbit (fQuot fPi)
open Verify.AtomicSemantics (Move WordState wordRun eval_wordRun evalState)

def spellShort (w : String) : List Letter :=
  w.toList.map (fun a => if a='x' then (0,true) else if a='X' then (0,false)
    else if a='y' then (1,true) else (1,false))

/-- Exact candidate representatives, provided as finite data. Relevance is
proved below by comparing the full interior stacks to the raw chronology,
not by a hash or equality of merely conjugate normal forms. -/
def shortTable : List (String × String) :=
  [("","xxYYYYYXyyyyy"),
   ("","YYYYYxyyyyyXX"),
   ("","YYYYYxyyyyyXX"),
   ("","xxYYYYYXyyyyy"),
   ("","xxYYYYYXyyyyy"),
   ("xxYYYYYXyyyyy","xxYYYYYXyyyyy"),
   ("xxYYYYYXyyyyyxxYYYYYXyyyyy","xxYYYYYXyyyyy"),
   ("xxYYYYYXyyyyyxxYYYYYXyyyyy","YYYYYxyyyyyXX"),
   ("xxYYYYYXyyyyyxxYYYYYXyyyyy","xxYYYYYXyyyyy"),
   ("YYYYYxyyyyyXXYYYYYxyyyyyXX","xxYYYYYXyyyyy"),
   ("YYYYYxyyyyyXX","xxYYYYYXyyyyy"),
   ("xxYYYYYXyyyyy","xxYYYYYXyyyyy"),
   ("xYYYYYXyyyyyx","xxYYYYYXyyyyy"),
   ("xYYYYYXyyyyyx","xYYYYYXyyyyyx"),
   ("xYYYYYXyyyyyx","yxYYYYYXyyyyyxY"),
   ("xYYYYYXyyyyyx","yyxYYYYYXyyyyyxYY"),
   ("xYYYYYXyyyyyx","yyyxYYYYYXyyyyyxYYY"),
   ("xYYYYYXyyyyyx","yyyXYYYYYxyyyyyXYYY"),
   ("xYYYYYXyyyyyx","Y"),
   ("xYYYYYXyyyyyx","y"),
   ("xxYYYYYXyyyyy","y"),
   ("xxYYYYYXyyyy","y"),
   ("xxYYYYYXyyyy","yyyxYYYX"),
   ("xxYYYYYXyyyyyyyxYYYX","yyyxYYYX"),
   ("xxYYYYYXyyyyyyyxYYYX","xyyyXYYY"),
   ("xxYYYYYXyyyyyyyxYYYX","xyyXYYYYYYYxyyyyyXX"),
   ("xxYYYYYXyyyyyyyxYYYX","xxYYYYYXyyyyyyyxYYX"),
   ("xYYYYYXyyyyyyyxYYY","xxYYYYYXyyyyyyyxYYX"),
   ("YxYYYYYXyyyyyyyxYY","xxYYYYYXyyyyyyyxYYX"),
   ("xYxYYYYYXyyyyyyyxYYX","xxYYYYYXyyyyyyyxYYX"),
   ("YxYYYYYXyyyyyyyxYY","xxYYYYYXyyyyyyyxYYX"),
   ("YYxYYYYYXyyyyyyyxY","xxYYYYYXyyyyyyyxYYX"),
   ("xYYxYYYYYXyyyyyyyxYX","xxYYYYYXyyyyyyyxYYX"),
   ("YYxYYYYYXyyyyyyyxY","xxYYYYYXyyyyyyyxYYX"),
   ("YYYxYYYYYXyyyyyyyx","xxYYYYYXyyyyyyyxYYX"),
   ("xYYYxYYYYYXyyyyyyy","xxYYYYYXyyyyyyyxYYX"),
   ("xYYYxYYYYYXyyyyyyy","xYYYYYXyyyyyyyxYY"),
   ("xYYYxYYYYYXyyyyyyy","YxYYYYYXyyyyyyyxY"),
   ("xYYYxYYYYYXyyyyyyy","xYxYYYYYXyyyyyyyxYX"),
   ("xYYYxYYYYYXyyyyyyy","YxYYYYYXyyyyyyyxY"),
   ("xYYYxYYYYYXyyyyyyy","YYxYYYYYXyyyyyyyx"),
   ("xYYYxYYYYYXyyyyyyy","xYYxYYYYYXyyyyyyy"),
   ("xYYYxYYYYYXyyyyyyy","YYxYYYYYXyyyyyyyx"),
   ("xYYYxYYYYYXyyyyyyy","YYYxYYYYYXyyyyyyyxy"),
   ("xYYYxYYYYYXyyyyyyy","xYYYxYYYYYXyyyyyyyxYYYXyyy"),
   ("xYYYxYYYYYXyyyyyyy","YYYxYYYYYXyyyyyyyxy"),
   ("xYYYxYYYYYXyyyyyyy","YYYYxYYYYYXyyyyyyyxyy"),
   ("xYYYxYYYYYXyyyyyyy","xYYYYxYYYYYXyyyyyyyxyyX"),
   ("xYYYxYYYYYXyyyyyyy","YYYYxYYYYYXyyyyyyyxyy"),
   ("xYYYxYYYYYXyyyyyyy","YYYYYxYYYYYXyyyyyyyxyyy"),
   ("xYYYxYYYYYXyyyyyyy","xYYYYYxYYYYYXyyyyyyyxyyyX"),
   ("xYYYxYYYYYXyyyyyyy","YYYYYxYYYYYXyyyyyyyxyyy"),
   ("xYYYxYYYYYXyyyyyyy","YYYYYYxYYYYYXyyyyyyyxyyyy"),
   ("xYYYxYYYYYXyyyyyyy","xYYYYYYxYYYYYXyyyyyyyyyy"),
   ("xYYYxYYYYYXyyyyyyy",""),
   ("xYYYxYYYYYXyyyyyyy",""),
   ("xYYYxYYYYYXyyyyyyy",""),
   ("xYYYxYYYYYXyyyyyyy","YYYYYYYxyyyyyXyyyX"),
   ("xYYYxYYYYYXyyyyyyy","xYYYxYYYYYXyyyyyyy"),
   ("YYYYYYYxyyyyyXyyyX","xYYYxYYYYYXyyyyyyy"),
   ("","xYYYxYYYYYXyyyyyyy"),
   ("","xYYYxYYYYYXyyyyyyy"),
   ("","xYYYxYYYYYXyyyyyyy")]

def shortCut (i : ℕ) : WordState :=
  let (a,b) := shortTable[i]?.getD ("","")
  (spellShort a,spellShort b)

def admitsShort (i : ℕ) : Bool :=
  decide (interior (rawCut i).1=interior (shortCut i).1 ∧ interior (rawCut i).2=interior (shortCut i).2)

theorem short_shapes : shortTable.length=63 ∧ (shortTable.map (fun p => max p.1.length p.2.length)).foldl max 0=26 := by decide +kernel

theorem short_proof : (List.range 63).all admitsShort=true := by decide +kernel

theorem short_project (i : ℕ) (hi : i≤62) :
    project (evalState (rawCut i))=project (evalState (shortCut i)) := by
  have b := List.all_eq_true.mp short_proof i (List.mem_range.mpr (by omega))
  have h : interior (rawCut i).1=interior (shortCut i).1 ∧ interior (rawCut i).2=interior (shortCut i).2 :=
    of_decide_eq_true b
  apply Prod.ext
  · change fPi (FreeGroup.mk (rawCut i).1)=fPi (FreeGroup.mk (shortCut i).1)
    rw [←(interior_exact (rawCut i).1).1,←(interior_exact (shortCut i).1).1,h.1]
  · change fPi (FreeGroup.mk (rawCut i).2)=fPi (FreeGroup.mk (shortCut i).2)
    rw [←(interior_exact (rawCut i).2).1,←(interior_exact (shortCut i).2).1,h.2]

theorem nielsen_project (p : WordState) (ns : List Move) (hn : NOnly ns) :
    project (evalState (wordRun ns p))=AK3.RestartExit.basisRun (basisOf ns) (project (evalState p)) := by
  rw [eval_wordRun,n_run ns hn,project_basis_run]

theorem short_terminal (i : ℕ) (hi : i≤62) (ns : List Move) (hn : NOnly ns) :
    terminalB (wordRun ns (rawCut i))=terminalB (wordRun ns (shortCut i)) := by
  have eq : project (evalState (wordRun ns (rawCut i)))=project (evalState (wordRun ns (shortCut i))) := by
    rw [nielsen_project _ ns hn,nielsen_project _ ns hn,short_project i hi]
  apply Bool.eq_iff_iff.mpr
  rw [rowsB_exact,rowsB_exact,eq]

open Lean in
run_cmd do
  for d in [``short_shapes,``short_proof,``short_project,``nielsen_project,``short_terminal] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
