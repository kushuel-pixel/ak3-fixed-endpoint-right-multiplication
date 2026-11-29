import AK3LiftCubicFourPathAction
import AK3LiftCubicMixedTriples

/-! An ordered row replay of the radius-8646 word and its fixed-quotient obstruction. -/
namespace AK3.Lift.CubicFourPathReplay

set_option maxRecDepth 45000
set_option maxHeartbeats 6000000

open DeepReturn CubicTrial CubicConjugators PackedMatrix CubicRowReading
open scoped Matrix

private instance : Fact (3 < base) := ⟨by decide⟩
variable {n : ℕ} [Fact (n*(3*3) < base)] {rep : F →* (Table n 3)ˣ}

/-- A row and its last shift index. Consecutive factors need only the index difference. -/
private def advance (y : ∀ k : ℤ, RowReading rep (Y^k)) (d : ∀ k : ℤ, RowReading rep (discrepancy^k))
    (s : ℤ × ℕ) (p : ℤ × ℤ) : ℤ × ℕ :=
  (p.1,(d p.2).run ((y (p.1-s.1)).run s.2))

private def finish (y : ∀ k : ℤ, RowReading rep (Y^k)) (d : ∀ k : ℤ, RowReading rep (discrepancy^k))
    (s : ℤ × ℕ) (xs : List (ℤ × ℤ)) : ℕ :=
  let t := xs.foldl (advance y d) s
  (y (-t.1)).run t.2

private theorem finish_sound (y : ∀ k : ℤ, RowReading rep (Y^k))
    (d : ∀ k : ℤ, RowReading rep (discrepancy^k)) (s : ℤ × ℕ) (xs : List (ℤ × ℤ)) :
    row 3 (finish y d s xs) = row 3 s.2 ᵥ* (rep (Y^(-s.1) * shiftProduct xs)).val.mat := by
  induction xs generalizing s with
  | nil => simpa [finish,shiftProduct] using (y (-s.1)).sound s.2
  | cons p xs ih =>
    rcases p with ⟨k,m⟩
    change row 3 (finish y d (advance y d s (k,m)) xs) = _
    rw [ih]
    simp only [advance,(d m).sound,(y (k-s.1)).sound,Matrix.vecMul_vecMul,
      ← mat_mul,← Units.val_mul,← map_mul]
    have h : k-s.1 = -s.1+k := by omega
    rw [h,zpow_add,shiftProduct,translateD,conj_zpow,zpow_neg]
    group

/-- Read every signed Laurent word in its given order, for arbitrary integer gaps. -/
def shiftReading (y : ∀ k : ℤ, RowReading rep (Y^k)) (d : ∀ k : ℤ, RowReading rep (discrepancy^k))
    (xs : List (ℤ × ℤ)) : RowReading rep (shiftProduct xs) :=
  ⟨fun u => finish y d (0,u) xs, fun u => by simpa using finish_sound y d (0,u) xs⟩

private theorem row_obstruction {w : F} (a : RowReading rep w) (br : RowReading rep r)
    (be : RowReading rep e) (u : ℕ) (j : Fin n)
    (apart : row 3 (br.run (a.run u)) j ≠ row 3 (a.run (be.run u)) j) : rep (w*r*w⁻¹) ≠ rep e := by
  intro h
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul,← map_mul,← map_mul] at h
  have hl := (a.mul br).sound u
  have hr := (be.mul a).sound u
  rw [h,← hr] at hl
  exact apart (congrFun hl j)


open CubicTarget CubicMixedTriples MiddleWord RowBlocks
open CubicFourPathAction (checked)

private instance : Fact (99*(3*3) < base) := ⟨by decide⟩
private abbrev action := CubicPathTable.action checked

attribute [local irreducible] radius8646Factors

private def wordReading : RowReading action radius8646Word := by
  unfold radius8646Word
  exact (shiftReading
    (signed (onRow (CubicPathTable.ry checked)) (onRow (CubicPathTable.ryi checked)))
    (signed (onRow (CubicPathTable.rd checked)) (onRow (CubicPathTable.rdi checked)))
    radius8646Factors).mul (onRow (CubicPathTable.rz checked))

private def readR := onRow (CubicPathTable.rr checked)
private def readE := onRow (CubicPathTable.re checked)

/-- Row 3 reads the coefficient of t³ in the upper-right entry. -/
def endpointDigits : ℕ × ℕ :=
  (entry 3 (readR.run (wordReading.run (base^3))) 98,
   entry 3 (wordReading.run (readE.run (base^3))) 98)

attribute [local irreducible] radius8646Word wordReading readR readE in
theorem excludes_after_insertions_of_digits (digits : endpointDigits = (1,2)) {c : F}
    (same : rowProjection cube c = rowProjection cube v) :
    rowProjection (powerCandidate 6*c) (radius8646Word*r*radius8646Word⁻¹) ≠ rowProjection (powerCandidate 6*c) e := by
  intro hit
  have hg := congrArg (CubicPathTable.fromQ checked) (witness_in_quotient same hit)
  rw [CubicPathTable.fromQ_project,CubicPathTable.fromQ_project] at hg
  apply row_obstruction wordReading readR readE (base^3) (98 : Fin 99) _ hg
  have l := congrArg (fun p : ℕ × ℕ => (p.1 : ZMod 3)) digits
  have r' := congrArg (fun p : ℕ × ℕ => (p.2 : ZMod 3)) digits
  exact fun eq => (by decide : (1 : ZMod 3) ≠ 2) (l.symm.trans (eq.trans r'))

-- Replay the two coordinates with the compiled row evaluator. The theorem
-- above exposes the numeric premise separately for kernel-level callers.
run_cmd do
  let pair := endpointDigits
  unless pair == (1,2) do throwError m!"four-path endpoint digits: {pair}"

open Lean in
run_cmd do
  for n in [``shiftReading, ``excludes_after_insertions_of_digits] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicFourPathReplay
