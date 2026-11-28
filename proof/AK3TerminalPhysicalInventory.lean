import AK3TerminalPhysicalAll

namespace AK3.Terminal.Frontier
open AK3.Terminal.Normalize (Letter normalize signSum rowB)
open Verify.AtomicSemantics (Move wordRun moveId)
open AK3.Class31Route (S)

inductive RowResult where
  | passes
  | zeroNonidentity
  | lengthMismatch
  | affineMismatch
  deriving DecidableEq

/-- Explanation codes use the same sign-normalized core as rowB.
Zero height is separate from the nonzero cyclic x-length comparison. -/
def rowReason (w : List Letter) : RowResult :=
  let r := normalize w
  let h := signSum r.2.2
  if h=0 then (if rowB w then .passes else .zeroNonidentity)
  else
    let s := if 0<h then r.2.2 else (normalize (FreeGroup.invRev w)).2.2
    if s.length≠h.natAbs then .lengthMismatch
    else (if rowB w then .passes else .affineMismatch)

theorem reason_length_rejects (w : List Letter)
    (h : rowReason w=.lengthMismatch) : rowB w=false := by
  simp only [rowReason] at h
  unfold rowB
  dsimp only
  split at h
  · split at h <;> contradiction
  · rename_i hz
    rw [ite_eq_right hz]
    split
    · rename_i hp
      rw [ite_eq_left hp] at h
      split at h
      · rename_i len
        simp [AK3.Terminal.Normalize.gateB,len]
      · split at h <;> contradiction
    · rename_i hp
      rw [ite_eq_right hp] at h
      split at h
      · rename_i len
        simp [AK3.Terminal.Normalize.gateB,len]
      · split at h <;> contradiction

def reasons : List RowResult :=
  (List.range 63).flatMap (fun i => [rowReason (rawCut i).1, rowReason (rawCut i).2])

theorem row_inventory :
    reasons.count .passes=11 ∧ reasons.count .zeroNonidentity=7 ∧
    reasons.count .lengthMismatch=108 ∧ reasons.count .affineMismatch=0 := by decide +kernel

theorem one_length_failure_at_every_cut :
    (List.range 63).all (fun i => decide
      (rowReason (rawCut i).1=.lengthMismatch ∨ rowReason (rawCut i).2=.lengthMismatch))=true := by
  decide +kernel

def bothLive (i : ℕ) : Bool :=
  signSum (normalize (rawCut i).1).2.2 != 0 &&
  signSum (normalize (rawCut i).2).2.2 != 0

theorem both_live_count : ((List.range 63).filter bothLive).length=45 := by decide +kernel

def macroCuts : List ℕ := (List.range 17).map (fun i => (prefixRaw i).length)

theorem exact_macro_cut_ids :
    macroCuts=[0,3,4,5,11,16,19,20,21,22,23,26,53,54,55,61,62] := by decide +kernel

theorem all_macro_cuts_are_physical :
    (List.range 17).all (fun i => decide (rawItinerary.take (prefixRaw i).length=prefixRaw i))=true := by
  decide +kernel

theorem new_physical_cuts : ((List.range 63).filter (fun i => !macroCuts.contains i)).length=46 := by
  decide +kernel

open Lean in
run_cmd do
  for d in [``reason_length_rejects,``row_inventory,``one_length_failure_at_every_cut,
    ``both_live_count,``exact_macro_cut_ids,``all_macro_cuts_are_physical,``new_physical_cuts] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Frontier
