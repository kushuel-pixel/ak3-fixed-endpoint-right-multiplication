import EndpointParity

namespace AK3.SSeven.Endpoint
open Verify.AtomicSemantics FreeGroup

/-- true = first-row multiplication; false = second-row multiplication. -/
def row : Move → Option Bool
  | .m2 | .m3 => some true
  | .m4 | .m5 => some false
  | _ => none

def schedule (ms : List Move) : List Bool := ms.filterMap row

def firsts (bs : List Bool) : Nat := bs.count true
def seconds (bs : List Bool) : Nat := bs.count false

theorem schedule_firsts (ms : List Move) : firsts (schedule ms) = aCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m <;>
      simp_all [schedule, row, List.filterMap_cons, firsts, aCount, aInc, Nat.add_comm]

theorem schedule_seconds (ms : List Move) : seconds (schedule ms) = bCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m <;>
      simp_all [schedule, row, List.filterMap_cons, seconds, bCount, bInc, Nat.add_comm]

theorem schedule_size (ms : List Move) : (schedule ms).length = aCount ms + bCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold schedule at ih
    cases m <;>
      simp [schedule, row, List.filterMap_cons, aCount, bCount, aInc, bInc, ih] <;> omega

inductive Zone where
  | start | middle | tail | interior
  deriving DecidableEq, Repr

def zoneStep : Zone → Bool → Zone
  | .start, true => .start
  | .start, false => .middle
  | .middle, false => .middle
  | .middle, true => .tail
  | .tail, true => .tail
  | .tail, false => .interior
  | .interior, _ => .interior

def zoneGood (s : GroupState) : Zone → Prop
  | .start => Signed fC (commonMap s.1) ∧ commonMap s.2 = 1
  | .middle => Signed fC (commonMap s.1)
  | .tail => commonMap s.2 = 1 → Signed fC (commonMap s.1)
  | .interior => True

def withMove (z : Zone) (m : Move) : Zone := (row m).elim z (zoneStep z)

theorem zoneGood_step (s : GroupState) (z : Zone) (m : Move) (H : zoneGood s z) :
    zoneGood (groupStep m s) (withMove z m) := by
  rcases s with ⟨g,h⟩
  cases z <;> cases m <;> simp_all [zoneGood,withMove,row,zoneStep,groupStep,Verify.X,Verify.Y]

theorem zoneGood_run (ms : List Move) (s : GroupState) (z : Zone) (H : zoneGood s z) :
    zoneGood (groupRun ms s) ((schedule ms).foldl zoneStep z) := by
  induction ms generalizing s z with
  | nil => exact H
  | cons m ms ih =>
    have K := ih _ _ (zoneGood_step s z m H)
    cases m <;> simpa only [groupRun,schedule,List.filterMap_cons,row,withMove,Option.elim,List.foldl_cons] using K

theorem interior_needed (fixed_not_signed : ¬ Signed fC (commonMap (mk aWord))) (ms : List Move) (H : groupRun ms fixedStart = fixedEnd) :
    (schedule ms).foldl zoneStep .start = .interior := by
  have J := zoneGood_run ms fixedStart .start ⟨Or.inl (IsConj.refl _),common_r⟩
  rw [H] at J
  cases E : (schedule ms).foldl zoneStep .start with
  | start => rw [E] at J; exact False.elim (fixed_not_signed J.1)
  | middle => rw [E] at J; exact False.elim (fixed_not_signed J)
  | tail => rw [E] at J; exact False.elim (fixed_not_signed (J common_b))
  | interior => rfl

end AK3.SSeven.Endpoint
