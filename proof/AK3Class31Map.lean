import AK3Class31Entry
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.Class31Map
open Verify.AtomicSemantics
open AK3.Class31Entry

def state (f : Verify.F →* Verify.F) (s : GroupState) : GroupState :=
  (f s.1,f s.2)

theorem conj_second (g r s : Verify.F) :
    Reach (r,s) (r,g*s*g⁻¹) := by
  exact reach_trans (reach_swap r s) (reach_trans
    (AK3.FixedRelatorMoves.conj_first g s r) (reach_swap _ _))

private theorem mappedFirst (f : Verify.F →* Verify.F) (g r t : Verify.F) :
    Reach (f r,f t) (f (g*r*g⁻¹),f t) := by
  simp only [map_mul,map_inv]
  exact AK3.FixedRelatorMoves.conj_first (f g) (f r) (f t)

private theorem mappedSecond (f : Verify.F →* Verify.F) (g r t : Verify.F) :
    Reach (f r,f t) (f r,f (g*t*g⁻¹)) := by
  simp only [map_mul,map_inv]
  exact conj_second (f g) (f r) (f t)

/-- Conjugations at generator images are expanded into actual original moves. -/
theorem map_step (f : Verify.F →* Verify.F) (m : Move) (s : GroupState) :
    Reach (state f s) (state f (groupStep m s)) := by
  rcases s with ⟨r,t⟩
  cases m
  case m0 => exact ⟨[.m0], by simp [state,groupRun,groupStep]⟩
  case m1 => exact ⟨[.m1], by simp [state,groupRun,groupStep]⟩
  case m2 => exact ⟨[.m2], by simp [state,groupRun,groupStep]⟩
  case m3 => exact ⟨[.m3], by simp [state,groupRun,groupStep]⟩
  case m4 => exact ⟨[.m4], by simp [state,groupRun,groupStep]⟩
  case m5 => exact ⟨[.m5], by simp [state,groupRun,groupStep]⟩
  case m6 => exact mappedFirst f Verify.x r t
  case m7 =>
    change Reach (f r,f t) (f (Verify.X*r*Verify.x),f t)
    exact (by simpa only [Verify.X,inv_inv] using mappedFirst f Verify.X r t)
  case m8 => exact mappedFirst f Verify.y r t
  case m9 =>
    change Reach (f r,f t) (f (Verify.Y*r*Verify.y),f t)
    exact (by simpa only [Verify.Y,inv_inv] using mappedFirst f Verify.Y r t)
  case m10 => exact mappedSecond f Verify.x r t
  case m11 =>
    change Reach (f r,f t) (f r,f (Verify.X*t*Verify.x))
    exact (by simpa only [Verify.X,inv_inv] using mappedSecond f Verify.X r t)
  case m12 => exact mappedSecond f Verify.y r t
  case m13 =>
    change Reach (f r,f t) (f r,f (Verify.Y*t*Verify.y))
    exact (by simpa only [Verify.Y,inv_inv] using mappedSecond f Verify.Y r t)

theorem map_run (f : Verify.F →* Verify.F) (ms : List Move) (s : GroupState) :
    Reach (state f s) (state f (groupRun ms s)) := by
  induction ms generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons m ms ih => exact reach_trans (map_step f m s) (ih (groupStep m s))

theorem map_reach (f : Verify.F →* Verify.F) {s t : GroupState}
    (h : Reach s t) : Reach (state f s) (state f t) := by
  obtain ⟨ms,hm⟩ := h
  exact hm ▸ map_run f ms s

open Lean in
run_cmd do
  for n in [``conj_second,``map_step,``map_run,``map_reach] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.Class31Map
