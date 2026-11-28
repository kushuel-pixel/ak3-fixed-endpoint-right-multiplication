import AK3TerminalFrontierMacro
import AK3TerminalNormalEnd

namespace AK3.Terminal.Frontier
open AK3.Terminal (Letter)
open AK3.Class31Route (S)
open AK3.Terminal.Normalize (normalize signSum)
open Verify.AtomicSemantics (Move WordState moveId wordRun evalState)

private def x : Letter := (0,true)
private def X : Letter := (0,false)
private def y : Letter := (1,true)
private def Y : Letter := (1,false)

/-- Fixed 16-macro author route, ordered exactly as four_intervals.py PATH,
at research commit 3e53fc7d886509ba830f3072f64dddc839b516ed. The final
block uses H⁻¹=xYX in the two stated powers, no author move reorder. -/
def itinerary : List PaperMove :=
  [.nielsen true true false,
   .invert false,
   .nielsen false false true,
   .swap,
   .conjugate [X] [y,y,y,X],
   .nielsen true true false,
   .conjugate [x] [],
   .nielsen false false false,
   .conjugate [] [x],
   .nielsen false false true,
   .nielsen true true true,
   .conjugate [x,Y,X,x,Y,X,x,Y,X] [x,Y,X,x,Y,X,x,Y,X,x,Y,X,x,Y,X,x,Y,X],
   .nielsen true false false,
   .nielsen false false false,
   .swap,
   .invert false]

def prefixRaw (i : ℕ) : List Move := (itinerary.take i).flatMap PaperMove.raw

def actual (i : ℕ) : WordState := wordRun (prefixRaw i) S

theorem actual_exact (i : ℕ) :
    evalState (actual i)=paperRun (itinerary.take i) (evalState S) :=
  literal_expanded_exact _ _

theorem all_raw_ids :
    (itinerary.map (fun m => m.raw.map moveId)) =
  [[1,4,1],
    [0],
    [2],
    [2,5,1,0,2,0],
    [7,11,12,12,12],
    [1,4,1],
    [6],
    [3],
    [10],
    [2],
    [1,5,1],
    [7,9,6,7,9,6,7,9,6,11,13,10,11,13,10,11,13,10,11,13,10,11,13,10,11,13,10],
    [5],
    [3],
    [2,5,1,0,2,0],
    [0]] ∧ (prefixRaw 16).length=62 := by decide +kernel

def mixed (i : ℕ) : Bool :=
  signSum (normalize (actual i).1).2.2 != 0 &&
    signSum (normalize (actual i).2).2.2 != 0

theorem mixed_boundaries :
    (List.range 17).filter mixed = [3,4,5,11,12] := by decide +kernel

open Lean in
run_cmd do
  for d in [``actual_exact,``all_raw_ids,``mixed_boundaries] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
