import AK3TerminalSPSMData

namespace AK3.Terminal.SPSM
open AK3.Class31Route (S)
open Verify.AtomicSemantics (WordState Move wordStep wordRun)

private theorem wordAppend (a b : List Move) (p : WordState) :
    wordRun (a++b) p=wordRun b (wordRun a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons m a ih => exact ih _

def oneCheck (i : ℕ) : Bool :=
  decide (wordStep (moves[i]?.getD .m0) (row i)=row (i+1))

theorem rows_sizes : row 0=S ∧ rawRows.length=109 := by decide +kernel

theorem window_rows (a n i : ℕ) (h : (List.range' a n).all oneCheck=true)
    (l : a ≤ i) (r : i<a+n) : oneCheck i=true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨l,r⟩)

theorem row_exact_from (all : ∀ j<108, oneCheck j=true) (i : ℕ) (hi : i≤108) : rawCut i=row i := by
  induction i with
  | zero => exact rows_sizes.1.symm
  | succ i ih =>
    have hm : i<moves.length := by rw [exact_moves.2]; omega
    have same := of_decide_eq_true (all i (by omega))
    change wordStep (moves[i]?.getD .m0) (row i)=row (i+1) at same
    rw [List.getElem?_eq_getElem hm,Option.getD_some] at same
    unfold rawCut
    rw [List.take_succ_eq_append_getElem hm,wordAppend,show wordRun (moves.take i) S=row i from ih (by omega)]
    exact same

open Lean in
run_cmd do
  for d in [``AK3.Terminal.SPSM.exact_moves,``rows_sizes,``window_rows,``row_exact_from] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Terminal.SPSM
