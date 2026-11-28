import AK3Class31Route
import AK3Class31Entry
import Mathlib.Tactic.Ring
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.Class31Height
open Verify.AtomicSemantics
open AK3.Class31Route
open AK3.Class31Entry

/-- Signed exponent of the chosen free generator. -/
def exponent (i : Fin 2) (r : Verify.F) : ℤ :=
  (FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)) r).toAdd

@[simp] theorem exponent_mul (i : Fin 2) (r t : Verify.F) :
    exponent i (r * t) = exponent i r + exponent i t := by
  exact congrArg Multiplicative.toAdd (map_mul (FreeGroup.lift _) r t)

@[simp] theorem exponent_inv (i : Fin 2) (r : Verify.F) :
    exponent i r⁻¹ = -exponent i r := by
  exact congrArg Multiplicative.toAdd (map_inv (FreeGroup.lift _) r)

def det (s : GroupState) : ℤ :=
  exponent 0 s.1 * exponent 1 s.2 - exponent 1 s.1 * exponent 0 s.2

theorem det_step (m : Move) (s : GroupState) :
    det (groupStep m s) = det s ∨ det (groupStep m s) = -det s := by
  rcases s with ⟨r,t⟩
  cases m <;> simp [groupStep, det, Verify.X, Verify.Y]
  case m0 => exact Or.inr (by ring)
  case m1 => exact Or.inr (by ring)
  all_goals exact Or.inl (by ring)

theorem det_abs_step (m : Move) (s : GroupState) :
    (det (groupStep m s)).natAbs = (det s).natAbs := by
  rcases det_step m s with h | h
  · rw [h]
  · rw [h, Int.natAbs_neg]

theorem det_abs_run (ms : List Move) (s : GroupState) :
    (det (groupRun ms s)).natAbs = (det s).natAbs := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => exact (ih (groupStep m s)).trans (det_abs_step m s)

theorem q_exponents : exponent 0 qF = 1 ∧ exponent 1 qF = 0 := by
  constructor <;>
    unfold qF Q q evalState exponent <;>
    rw [FreeGroup.lift_mk] <;> rfl

theorem S_det : det (evalState S) = 1 := by
  unfold det evalState S exponent
  repeat rw [FreeGroup.lift_mk]
  rfl

theorem S_reach_det {v : GroupState} (h : Reach (evalState S) v) :
    (det v).natAbs = 1 := by
  obtain ⟨ms,hm⟩ := h
  rw [← hm, det_abs_run, S_det]
  rfl

theorem mate_height_abs (b : Verify.F)
    (h : Reach (evalState S) (b,qF) ∨ Reach (evalState S) (qF,b)) :
    (exponent 1 b).natAbs = 1 := by
  have hl : det (b,qF) = -exponent 1 b := by simp [det, q_exponents.1, q_exponents.2]
  have hr : det (qF,b) = exponent 1 b := by simp [det, q_exponents.1, q_exponents.2]
  rcases h with h | h
  · simpa only [hl, Int.natAbs_neg] using S_reach_det h
  · simpa only [hr] using S_reach_det h

theorem mate_height (b : Verify.F)
    (h : Reach (evalState S) (b,qF) ∨ Reach (evalState S) (qF,b)) :
    exponent 1 b = 1 ∨ exponent 1 b = -1 := by
  have hb := mate_height_abs b h
  omega

open Lean in
run_cmd do
  for n in [``det_abs_run, ``S_det, ``mate_height] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Class31Height
