import AK3RestartActualPortsGeometry
import Mathlib.Data.Int.ModEq

namespace AK3.RestartPorts
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartBands (baseL)
open AK3.RestartCoset
noncomputable section
variable (J : Subgroup fQuot)

def yRel (c d : Cos J) : Prop := ∃ n : ℤ, rightMove J (fy^n) c = d

def ySetoid : Setoid (Cos J) where
  r := yRel J
  iseqv := {
    refl := fun c => ⟨0,by rw [zpow_zero,rightMove_one]⟩
    symm := by
      rintro c d ⟨n,rfl⟩
      exact ⟨-n,by rw [← rightMove_mul,← zpow_add,add_neg_cancel,zpow_zero,rightMove_one]⟩
    trans := by
      rintro c d e ⟨n,rfl⟩ ⟨m,rfl⟩
      exact ⟨n+m,by rw [zpow_add,rightMove_mul]⟩
  }

abbrev Lines := Quotient (ySetoid J)

def lineOf (c : Cos J) : Lines J := Quotient.mk _ c
theorem lineOf_eq (c d : Cos J) : lineOf J c = lineOf J d ↔ yRel J c d := Quotient.eq
theorem lineOf_yPow (c : Cos J) (n : ℤ) :
    lineOf J (rightMove J (fy^n) c) = lineOf J c :=
  ((lineOf_eq J c _).mpr ⟨n,rfl⟩).symm

private theorem lineOnto (v : Lines J) : ∃ c, lineOf J c = v := by
  induction v using Quotient.ind with
  | _ c => exact ⟨c,rfl⟩

def lineBase (v : Lines J) : Cos J := Classical.choose (lineOnto J v)
theorem lineBase_spec (v : Lines J) : lineOf J (lineBase J v) = v :=
  Classical.choose_spec (lineOnto J v)

private theorem offset_exists (c : Cos J) : yRel J (lineBase J (lineOf J c)) c :=
  (lineOf_eq J _ _).mp (lineBase_spec J (lineOf J c))

def offset (c : Cos J) : ℤ := Classical.choose (offset_exists J c)
theorem offset_spec (c : Cos J) :
    rightMove J (fy^(offset J c)) (lineBase J (lineOf J c)) = c :=
  Classical.choose_spec (offset_exists J c)

theorem offset_yPow (hL : baseL ≤ J) (hp : J ≠ ⊤) (c : Cos J) (n : ℤ) :
    offset J (rightMove J (fy^n) c) = offset J c + n := by
  have e := offset_spec J (rightMove J (fy^n) c)
  rw [lineOf_yPow] at e
  apply offset_unique J hL hp _ _ e
  rw [zpow_add,rightMove_mul,offset_spec]

theorem line_shift_iff (hL : baseL ≤ J) (hp : J ≠ ⊤) (c d : Cos J) (n : ℤ) :
    rightMove J (fy^n) c = d ↔
      lineOf J c = lineOf J d ∧ offset J d - offset J c = n := by
  constructor
  · intro e
    subst d
    exact ⟨(lineOf_yPow J c n).symm,by rw [offset_yPow J hL hp]; omega⟩
  · rintro ⟨L,H⟩
    have e : offset J d = offset J c+n := by omega
    have spec := offset_spec J d
    rw [← L,e,zpow_add,rightMove_mul,offset_spec] at spec
    exact spec

theorem edge_outgoing_residue (hL : baseL ≤ J) (hp : J ≠ ⊤) (c d : Cos J) :
    edgeOf J c = edgeOf J d ↔
      lineOf J c = lineOf J d ∧ Int.ModEq 3 (offset J c) (offset J d) := by
  rw [edge_iff_source,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨A,B⟩ := (line_shift_iff J hL hp c d (3*k)).mp h
    exact ⟨A,k,B⟩
  · rintro ⟨A,k,B⟩
    exact ⟨k,(line_shift_iff J hL hp c d (3*k)).mpr ⟨A,B⟩⟩

theorem edge_incoming_residue (hL : baseL ≤ J) (hp : J ≠ ⊤) (c d : Cos J) :
    edgeOf J c = edgeOf J d ↔
      lineOf J (rightMove J fx c) = lineOf J (rightMove J fx d) ∧
      Int.ModEq 4 (offset J (rightMove J fx c)) (offset J (rightMove J fx d)) := by
  rw [edge_iff_target,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨A,B⟩ := (line_shift_iff J hL hp (rightMove J fx c) (rightMove J fx d) (4*k)).mp h
    exact ⟨A,k,B⟩
  · rintro ⟨A,k,B⟩
    exact ⟨k,(line_shift_iff J hL hp (rightMove J fx c) (rightMove J fx d) (4*k)).mpr ⟨A,B⟩⟩

end
open Lean in
run_cmd do
  for n in [``offset_spec,``line_shift_iff,``edge_outgoing_residue,``edge_incoming_residue] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartPorts
