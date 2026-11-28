import AK3RestartRefinedSpelling
import AK3RestartFamilyBinding

namespace AK3.RestartSpelling
open AK3.RestartHistory (expPair exp_mul)
open AK3.RestartRefined (xCount)
open AK3.Class31Height (exponent)
open Verify.AtomicSemantics Verify.ReducedWords

def positives : Word → ℕ
  | [] => 0
  | (i,s)::t => (if i=0 ∧ s=true then 1 else 0)+positives t

def negatives : Word → ℕ
  | [] => 0
  | (i,s)::t => (if i=0 ∧ s=false then 1 else 0)+negatives t

theorem count_eq (w : Word) : xCount w = positives w + negatives w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i,s⟩ := x
    have head : (if i=0 then 1 else 0 : ℕ) =
        (if i=0 ∧ s=true then 1 else 0)+(if i=0 ∧ s=false then 1 else 0) := by
      fin_cases i <;> cases s <;> decide
    simp only [xCount,positives,negatives,ih]
    omega

private theorem letter_exp (i : Fin 2) (s : Bool) :
    exponent 0 (FreeGroup.mk [(i,s)]) =
      (if i=0 ∧ s=true then 1 else 0)-(if i=0 ∧ s=false then 1 else 0) := by
  fin_cases i <;> cases s <;> unfold exponent <;> rw [FreeGroup.lift_mk] <;> decide

theorem exponent_eq (w : Word) :
    (expPair (FreeGroup.mk w)).1 = (positives w : ℤ) - (negatives w : ℤ) := by
  induction w with
  | nil =>
    change exponent 0 (1 : Verify.F) = 0
    unfold exponent
    rw [map_one]; rfl
  | cons x w ih =>
    obtain ⟨i,s⟩ := x
    have e : FreeGroup.mk ((i,s)::w) = FreeGroup.mk [(i,s)] * FreeGroup.mk w :=
      by rw [FreeGroup.mul_mk]; rfl
    rw [e,exp_mul]
    change exponent 0 (FreeGroup.mk [(i,s)]) + (expPair (FreeGroup.mk w)).1 = _
    rw [letter_exp,ih]
    have hp : ((if i=0 ∧ s=true then 1 else 0 : ℕ) : ℤ) =
      (if i=0 ∧ s=true then 1 else 0 : ℤ) := by split <;> rfl
    have hn : ((if i=0 ∧ s=false then 1 else 0 : ℕ) : ℤ) =
      (if i=0 ∧ s=false then 1 else 0 : ℤ) := by split <;> rfl
    simp only [positives,negatives,Nat.cast_add,hp,hn]
    ring

theorem bounded_counts (w : Word) (h : expPair (FreeGroup.mk w) = (1,0))
    (small : xCount w ≤ 4) : positives w ≤ 2 ∧ negatives w ≤ 1 := by
  have e := exponent_eq w
  rw [h] at e
  have d := count_eq w
  change (1:ℤ) = _ at e
  omega

open Lean in
run_cmd do
  for d in [``count_eq,``exponent_eq,``bounded_counts] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSpelling
