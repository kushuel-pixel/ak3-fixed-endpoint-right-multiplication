import AK3RestartSlotRgs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

namespace AK3.RestartEncode
open AK3.RestartSlots
variable {α : Type} [DecidableEq α]

def register (seen : List α) (a : α) : List α :=
  if a∈seen then seen else seen++[a]

def orderedSeen (seen : List α) : List α → List α
  | [] => seen
  | a::xs => orderedSeen (register seen a) xs

def labels (seen : List α) : List α → List ℕ
  | [] => []
  | a::xs => seen.idxOf a :: labels (register seen a) xs

theorem register_prefix (seen : List α) (a : α) : seen <+: register seen a := by
  unfold register
  split
  · exact ⟨[],by simp⟩
  · exact ⟨[a],rfl⟩

theorem register_mem (seen : List α) (a b : α) :
    b ∈ register seen a ↔ b ∈ seen ∨ b=a := by
  by_cases h : a∈seen
  · simp only [register,ite_eq_left h]
    exact ⟨Or.inl,fun e => e.elim id (fun q => q ▸ h)⟩
  · simp only [register,ite_eq_right h,List.mem_append,List.mem_singleton]

theorem orderedSeen_mem (seen xs : List α) (a : α) :
    a ∈ orderedSeen seen xs ↔ a ∈ seen ∨ a ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [orderedSeen]
  | cons b xs ih =>
    rw [orderedSeen,ih,register_mem,List.mem_cons]
    tauto

theorem orderedSeen_prefix (seen xs : List α) : seen <+: orderedSeen seen xs := by
  induction xs generalizing seen with
  | nil => exact ⟨[],by simp [orderedSeen]⟩
  | cons a xs ih => exact (register_prefix seen a).trans (ih _)

theorem orderedSeen_nodup (seen xs : List α) (h : seen.Nodup) :
    (orderedSeen seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => exact h
  | cons a xs ih =>
    apply ih
    by_cases hm : a ∈ seen
    · simpa only [register,ite_eq_left hm] using h
    · rw [register,ite_eq_right hm]
      apply List.nodup_append.mpr
      refine ⟨h,by simp,?_⟩
      intro b hb c hc he
      have ec : c = a := List.mem_singleton.mp hc
      exact hm ((he.trans ec) ▸ hb)

theorem labels_length (seen xs : List α) : (labels seen xs).length = xs.length := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih => simp only [labels,List.length_cons,ih]

theorem labels_rgs (seen xs : List α) : Rgs seen.length (labels seen xs) := by
  induction xs generalizing seen with
  | nil => exact Rgs.nil _
  | cons a xs ih =>
    have h : seen.idxOf a ≤ seen.length := List.idxOf_le_length
    refine Rgs.cons h ?_
    have e : (register seen a).length = max seen.length (seen.idxOf a+1) := by
      by_cases hm : a∈seen
      · rw [register,ite_eq_left hm,Nat.max_eq_left (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem hm))]
      · rw [register,ite_eq_right hm,List.length_append,List.length_singleton,List.idxOf_eq_length hm]
        omega
    exact e ▸ ih (register seen a)

theorem labels_index (seen xs : List α) :
    labels seen xs = xs.map (fun a => (orderedSeen seen xs).idxOf a) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih =>
    simp only [labels,List.map_cons,orderedSeen]
    rw [ih (register seen a)]
    have hm : a ∈ register seen a := (register_mem seen a a).mpr (Or.inr rfl)
    have hi := (orderedSeen_prefix (register seen a) xs).idxOf_eq_of_mem hm
    rw [← hi]
    by_cases ha : a∈seen
    · rw [register,ite_eq_left ha]
    · rw [register,ite_eq_right ha,List.idxOf_append_of_notMem ha,List.idxOf_cons_self,
         Nat.add_zero,List.idxOf_eq_length ha]

theorem next_label (seen pre tail : List α) (a : α) :
    (labels seen (pre++a::tail))[pre.length]? = some ((orderedSeen seen pre).idxOf a) := by
  induction pre generalizing seen with
  | nil => rfl
  | cons v xs ih =>
    change (labels (register seen v) (xs++a::tail))[xs.length]? =
      some ((orderedSeen (register seen v) xs).idxOf a)
    exact ih _

theorem fresh_label (pre tail : List α) (a : α) (h : a ∉ pre) :
    (labels [] (pre++a::tail))[pre.length]? = some (orderedSeen [] pre).length := by
  have hm : a ∉ orderedSeen [] pre := by
    intro H
    rcases (orderedSeen_mem [] pre a).mp H with e | e
    · exact List.not_mem_nil e
    · exact h e
  rw [next_label,List.idxOf_eq_length hm]

end AK3.RestartEncode

open Lean in
run_cmd do
  for n in [``AK3.RestartEncode.labels_rgs,``AK3.RestartEncode.labels_index,
      ``AK3.RestartEncode.fresh_label,``AK3.RestartEncode.orderedSeen_nodup] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
