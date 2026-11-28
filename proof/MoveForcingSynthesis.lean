import EndpointParity

namespace AK3.SSeven.Endpoint.SubSynthesis
open Verify.AtomicSemantics FreeGroup

def row : Move → Option Bool
  | .m2 | .m3 => some true
  | .m4 | .m5 => some false
  | _ => none

def rowSchedule (ms : List Move) : List Bool := ms.filterMap row

local notation "A" => true
local notation "B" => false

def alternating : List (List Bool) := [[A,B,A,B,A,B], [B,A,B,A,B,A]]
def excluded : List (List Bool) :=
  [[A,B,B,A,B,B], [B,A,A,B,B,B], [B,A,B,B,A,B], [B,B,A,A,B,B],
   [B,B,A,B,B,A], [B,B,B,A,A,B]]
def covered : List (List Bool) := alternating ++ excluded

theorem row_count_A (ms : List Move) : (rowSchedule ms).count true = aCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      cases m <;> simp_all [rowSchedule, row, List.filterMap_cons, aCount, aInc, Nat.add_comm]

theorem row_count_B (ms : List Move) : (rowSchedule ms).count false = bCount ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      cases m <;> simp_all [rowSchedule, row, List.filterMap_cons, bCount, bInc, Nat.add_comm]

theorem consolidated {ms : List Move} (run : groupRun ms fixedStart = fixedEnd)
    (signed_sep : ¬ Signed fC (commonMap (mk aWord)))
    (cover : aCount ms + bCount ms = 6 → rowSchedule ms ∈ covered)
    (exclude : rowSchedule ms ∉ excluded) :
    2 ≤ aCount ms ∧ 3 ≤ bCount ms ∧ Even (aCount ms + bCount ms) ∧
      ((aCount ms = 3 ∧ bCount ms = 3 ∧
          aCount ms + bCount ms = 6 ∧ rowSchedule ms ∈ alternating) ∨
        8 ≤ aCount ms + bCount ms) := by
  have ha := first_two signed_sep ms run
  have hb := second_three signed_sep ms run
  have he := even_count ms run
  refine ⟨ha,hb,he,?_⟩
  by_cases h : aCount ms + bCount ms = 6
  · have alt : rowSchedule ms ∈ alternating := by
      rcases List.mem_append.mp (cover h) with m | m
      · exact m
      · exact False.elim (exclude m)
    have hcA := row_count_A ms
    have hcB := row_count_B ms
    have hcount : (rowSchedule ms).count true = 3 ∧
        (rowSchedule ms).count false = 3 := by
      simpa [alternating] using (show ∀ t ∈ alternating,
          t.count true = 3 ∧ t.count false = 3 by decide +kernel) _ alt
    exact Or.inl ⟨hcA.symm.trans hcount.1, hcB.symm.trans hcount.2, h, alt⟩
  · obtain ⟨k,hk⟩ := he
    exact Or.inr (by omega)

#print axioms consolidated
end AK3.SSeven.Endpoint.SubSynthesis
