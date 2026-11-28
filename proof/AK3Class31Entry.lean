import AK3Class31Route
import AK3FixedRelatorMoves
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.Class31Entry
open Verify.AtomicSemantics
open AK3.Class31Route

def Reach (s t : GroupState) : Prop :=
  ∃ ms : List Move, groupRun ms s = t

theorem reach_trans {a b c : GroupState} (h1 : Reach a b) (h2 : Reach b c) :
    Reach a c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  exact ⟨u ++ v, (groupRun_append u v a).trans ((congrArg (groupRun v) hu).trans hv)⟩

theorem reach_symm {a b : GroupState} (h : Reach a b) : Reach b a := by
  obtain ⟨u, hu⟩ := h
  exact ⟨undo u, (congrArg (groupRun (undo u)) hu.symm).trans (undoRun u a)⟩

theorem reach_swap (a b : Verify.F) : Reach (a,b) (b,a) := by
  have h₁ : groupRun [.m2,.m5,.m2] (a,b) = (a*b*a⁻¹,a⁻¹) := by
    apply Prod.ext
    · simp only [groupRun, groupStep]
      group
    · simp only [groupRun, groupStep]
      group
  obtain ⟨ms, h₂⟩ := AK3.FixedRelatorMoves.conj_first a⁻¹ (a*b*a⁻¹) a⁻¹
  have he : a⁻¹ * (a*b*a⁻¹) * (a⁻¹)⁻¹ = b := by group
  rw [he] at h₂
  have h₃ : groupRun [.m1] (b,a⁻¹) = (b,a) := by
    simp only [groupRun,groupStep,inv_inv]
  exact reach_trans ⟨_, h₁⟩ (reach_trans ⟨_, h₂⟩ ⟨_, h₃⟩)

def f : Verify.F := (evalState Q).1
def qF : Verify.F := (evalState Q).2
def flip (b : Verify.F) (invFirst : Bool) : Verify.F := if invFirst then b⁻¹ else b

/-- Explicit normal-closure difference after a lifted signed conjugation.
This is a sufficient premise, not a claim that all mates have such a witness. -/
def Aligned (b : Verify.F) : Prop :=
  ∃ (z : Verify.F) (e : Bool),
    f * (z * flip b e * z⁻¹)⁻¹ ∈ Subgroup.normalClosure ({qF} : Set Verify.F)

theorem aligned_mate_to_Q (b : Verify.F) (h : Aligned b) :
    Reach (b,qF) (evalState Q) := by
  obtain ⟨z, e, hn⟩ := h
  have hflip : Reach (b,qF) (flip b e,qF) := by
    cases e
    · exact ⟨[], rfl⟩
    · exact ⟨[.m0], rfl⟩
  have hc : Reach (flip b e,qF) (z * flip b e * z⁻¹,qF) :=
    AK3.FixedRelatorMoves.conj_first z (flip b e) qF
  let u := z * flip b e * z⁻¹
  have hm : Reach (u,qF) ((f*u⁻¹)*u,qF) :=
    AK3.FixedRelatorMoves.normalClosure_left qF (f*u⁻¹) u hn
  have he : ((f*u⁻¹)*u,qF) = evalState Q := by
    change ((f*u⁻¹)*u,qF) = (f,qF)
    apply Prod.ext
    · simp only [mul_assoc, inv_mul_cancel, mul_one]
    · rfl
  exact reach_trans hflip (reach_trans hc (he ▸ hm))

/-- The forward implication is unconditional. The converse needs alignment of the
particular mate reached in one of the rows. -/
theorem S_to_E3_iff_aligned_entry :
    Reach (evalState S) (evalState E3) ↔
      ∃ b : Verify.F, (Reach (evalState S) (b,qF) ∨ Reach (evalState S) (qF,b)) ∧ Aligned b := by
  constructor
  · intro h
    have hm : Reach (evalState S) (evalState Q) := reach_trans h ⟨undo route, backward⟩
    refine ⟨f, ⟨Or.inl hm, ⟨1,false,?_⟩⟩⟩
    simpa only [flip, Bool.false_eq_true, ite_false, one_mul, inv_one, mul_one, mul_inv_cancel] using
      (Subgroup.normalClosure ({qF} : Set Verify.F)).one_mem
  · rintro ⟨b, hb, ha⟩
    have hm : Reach (evalState S) (b,qF) :=
      hb.elim id (fun h => reach_trans h (reach_swap qF b))
    exact reach_trans (reach_trans hm (aligned_mate_to_Q b ha)) ⟨route, forward⟩

open Lean in
run_cmd do
  for n in [``reach_swap, ``aligned_mate_to_Q, ``S_to_E3_iff_aligned_entry] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Class31Entry
