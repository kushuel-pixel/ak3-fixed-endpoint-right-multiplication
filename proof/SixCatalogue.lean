import SixSchedule

namespace AK3.SSeven.Endpoint
open Verify.AtomicSemantics
set_option maxRecDepth 16000

structure BinaryRows where
  p : Bit
  q : Bit
  r : Bit
  s : Bit
  deriving DecidableEq

def binaryRows (s : GroupState) : BinaryRows := ⟨xp s.1,yp s.1,xp s.2,yp s.2⟩

def addRow (b : BinaryRows) : Bool → BinaryRows
  | true => { b with p := b.p+b.r, q := b.q+b.s }
  | false => { b with r := b.r+b.p, s := b.s+b.q }

theorem binaryRows_step (s : GroupState) (m : Move) :
    binaryRows (groupStep m s) = (row m).elim (binaryRows s) (addRow (binaryRows s)) := by
  rcases s with ⟨g,h⟩
  cases m <;> simp [binaryRows,groupStep,row,addRow,Verify.X,Verify.Y]

theorem binaryRows_run (ms : List Move) (s : GroupState) :
    binaryRows (groupRun ms s) = (schedule ms).foldl addRow (binaryRows s) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [groupRun,ih,binaryRows_step]
    cases m <;> simp only [schedule,List.filterMap_cons,row,Option.elim,List.foldl_cons]

def initialBits : BinaryRows := ⟨0,1,1,0⟩

theorem initial_bits : binaryRows fixedStart=initialBits := by
  simp only [binaryRows, xp, yp, ex_f, ey_f, ex_r, ey_r]
  decide +kernel

theorem final_bits : binaryRows fixedEnd=initialBits := by
  simp only [binaryRows, xp, yp, ex_a, ey_a, ex_b, ey_b]
  decide +kernel

theorem binary_return (ms : List Move) (H : groupRun ms fixedStart = fixedEnd) :
    (schedule ms).foldl addRow initialBits = initialBits := by
  rw [← initial_bits,← binaryRows_run,H,final_bits]
  exact initial_bits.symm

def allSchedules : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allSchedules n).map (true :: ·) ++ (allSchedules n).map (false :: ·)

theorem mem_allSchedules (bs : List Bool) : bs ∈ allSchedules bs.length := by
  induction bs with
  | nil => simp [allSchedules]
  | cons b bs ih =>
    cases b with
    | false =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨bs, ih, rfl⟩)
    | true =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨bs, ih, rfl⟩)

def possible (bs : List Bool) : Bool :=
  decide (2 ≤ firsts bs ∧ 3 ≤ seconds bs ∧
    bs.foldl addRow initialBits = initialBits ∧ bs.foldl zoneStep .start = .interior)

local notation "A" => true
local notation "B" => false

def sixCandidates : List (List Bool) :=
  [[A,B,A,B,A,B],[A,B,B,A,B,B],[B,A,A,B,B,B],[B,A,B,A,B,A],
   [B,A,B,B,A,B],[B,B,A,A,B,B],[B,B,A,B,B,A],[B,B,B,A,A,B]]

theorem exact_candidates : (allSchedules 6).filter possible = sixCandidates := by
  decide +kernel

/-- The eight schedules are necessary conditions, not eight positive witnesses.
    Inversions and generator conjugations can occur anywhere and are not counted. -/
theorem exact_six_necessary (signed_sep : ¬ Signed fC (commonMap (FreeGroup.mk aWord))) (ms : List Move) (H : groupRun ms fixedStart = fixedEnd)
    (N : aCount ms+bCount ms=6) : schedule ms ∈ sixCandidates := by
  have HA := first_two signed_sep ms H
  have HB := second_three signed_sep ms H
  have L : (schedule ms).length=6 := (schedule_size ms).trans N
  have M := mem_allSchedules (schedule ms)
  rw [L] at M
  rw [← exact_candidates]
  apply List.mem_filter.mpr
  refine ⟨M,?_⟩
  unfold possible
  exact decide_eq_true ⟨(schedule_firsts ms).symm ▸ HA,
    (schedule_seconds ms).symm ▸ HB, binary_return ms H, interior_needed signed_sep ms H⟩

theorem exact_six_word_necessary (signed_sep : ¬ Signed fC (commonMap (FreeGroup.mk aWord))) (ms : List Move)
    (H : wordRun ms (fWord,rWord) = inputPair) (N : aCount ms+bCount ms=6) :
    schedule ms ∈ sixCandidates := by
  have R := eval_wordRun ms (fWord,rWord)
  exact exact_six_necessary signed_sep ms (R.symm.trans (congrArg evalState H)) N

#print axioms exact_six_word_necessary
end AK3.SSeven.Endpoint
