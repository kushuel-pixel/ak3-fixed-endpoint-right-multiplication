import Verify.AtomicSemantics
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms
import Mathlib.Data.Fintype.Basic

namespace AK3.FixedRelatorMoves
open Verify.AtomicSemantics

private theorem run_append (a b : List Move) (u : GroupState) :
    groupRun (a ++ b) u = groupRun b (groupRun a u) := by
  induction a generalizing u with
  | nil => rfl
  | cons m a ih => exact ih (groupStep m u)

theorem left_mul_fixed (r s : Verify.F) :
    groupRun [.m0, .m3, .m0] (r, s) = (s * r, s) := by
  simp only [groupRun, groupStep, mul_inv_rev, inv_inv]

theorem left_mul_fixed_inv (r s : Verify.F) :
    groupRun [.m0, .m2, .m0] (r, s) = (s⁻¹ * r, s) := by
  simp only [groupRun, groupStep, mul_inv_rev, inv_inv]

/-- Every conjugator can be implemented by the actual single-letter first-coordinate moves. -/
theorem conj_first (z : Verify.F) : ∀ r s : Verify.F,
    ∃ a : List Move, groupRun a (r,s) = (z * r * z⁻¹,s) := by
  refine FreeGroup.induction_on (motive := fun k => ∀ r s : Verify.F,
    ∃ a : List Move, groupRun a (r,s) = (k * r * k⁻¹,s)) z ?_ ?_ ?_ ?_
  · intro r s
    exact ⟨[], by simp [groupRun]⟩
  · intro i r s
    fin_cases i
    · exact ⟨[.m6], rfl⟩
    · exact ⟨[.m8], rfl⟩
  · intro i _ r s
    fin_cases i
    · exact ⟨[.m7], by change (Verify.X * r * Verify.x,s) = (Verify.x⁻¹ * r * (Verify.x⁻¹)⁻¹,s); simp [Verify.X]⟩
    · exact ⟨[.m9], by change (Verify.Y * r * Verify.y,s) = (Verify.y⁻¹ * r * (Verify.y⁻¹)⁻¹,s); simp [Verify.Y]⟩
  · intro u v hu hv r s
    obtain ⟨b, hb⟩ := hv r s
    obtain ⟨a, ha⟩ := hu (v * r * v⁻¹) s
    refine ⟨b ++ a, ?_⟩
    rw [run_append, hb, ha]
    have h : u * (v * r * v⁻¹) * u⁻¹ = (u * v) * r * (u * v)⁻¹ := by
      group
    exact congrArg (fun x => (x,s)) h

private def CanLeft (s n : Verify.F) : Prop :=
  ∀ r : Verify.F, ∃ a : List Move, groupRun a (r,s) = (n * r,s)

private theorem can_conj (s n z : Verify.F) (h : CanLeft s n) :
    CanLeft s (z * n * z⁻¹) := by
  intro r
  obtain ⟨a, ha⟩ := conj_first z⁻¹ r s
  obtain ⟨b, hb⟩ := h (z⁻¹ * r * (z⁻¹)⁻¹)
  obtain ⟨c, hc⟩ := conj_first z (n * (z⁻¹ * r * (z⁻¹)⁻¹)) s
  refine ⟨a ++ (b ++ c), ?_⟩
  rw [run_append, ha, run_append, hb, hc]
  have he : z * (n * (z⁻¹ * r * (z⁻¹)⁻¹)) * z⁻¹ = (z * n * z⁻¹) * r := by
    group
  exact congrArg (fun x => (x,s)) he

private theorem can_mul (s u v : Verify.F) (hu : CanLeft s u) (hv : CanLeft s v) :
    CanLeft s (u * v) := by
  intro r
  obtain ⟨b, hb⟩ := hv r
  obtain ⟨a, ha⟩ := hu (v * r)
  refine ⟨b ++ a, ?_⟩
  rw [run_append, hb, ha, mul_assoc]

/-- Tested against the ordinary fourteen moves; exponent, witnesses and length are unrestricted. -/
theorem normalClosure_left (s n r : Verify.F) (hn : n ∈ Subgroup.normalClosure ({s} : Set Verify.F)) :
    ∃ a : List Move, groupRun a (r,s) = (n * r,s) := by
  have hboth : CanLeft s n ∧ CanLeft s n⁻¹ := by
    refine Subgroup.closure_induction (k := Group.conjugatesOfSet ({s} : Set Verify.F))
      (p := fun x _ => CanLeft s x ∧ CanLeft s x⁻¹) ?_ ?_ ?_ ?_ hn
    · intro x hx
      obtain ⟨y, hy, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      have hy' : y = s := Set.mem_singleton_iff.mp hy
      subst y
      obtain ⟨z, rfl⟩ := isConj_iff.mp h
      refine ⟨can_conj s s z (fun w => ⟨[.m0,.m3,.m0], left_mul_fixed w s⟩), ?_⟩
      have hInv : (z * s * z⁻¹)⁻¹ = z * s⁻¹ * z⁻¹ := by group
      rw [hInv]
      exact can_conj s s⁻¹ z (fun w => ⟨[.m0,.m2,.m0], left_mul_fixed_inv w s⟩)
    · constructor <;> intro w <;> exact ⟨[], by simp [groupRun]⟩
    · intro u v _ _ hu hv
      exact ⟨can_mul s u v hu.1 hv.1, by
        rw [mul_inv_rev]
        exact can_mul s v⁻¹ u⁻¹ hv.2 hu.2⟩
    · intro u _ hu
      exact ⟨hu.2, by simpa only [inv_inv] using hu.1⟩
  exact hboth.1 r

open Lean in
run_cmd do
  for decl in [``left_mul_fixed, ``left_mul_fixed_inv, ``conj_first, ``normalClosure_left] do
    let used ← Lean.collectAxioms decl
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms for {decl}: {used}"

end AK3.FixedRelatorMoves
