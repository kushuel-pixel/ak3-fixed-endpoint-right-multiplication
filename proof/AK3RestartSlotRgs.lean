import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.RestartSlots

/-- Restricted-growth suffixes with initial next permitted label `m`. Start at zero. -/
inductive Rgs : Nat → List Nat → Prop where
  | nil (m : Nat) : Rgs m []
  | cons {m a : Nat} {xs : List Nat} (h : a ≤ m)
      (tail : Rgs (max m (a + 1)) xs) : Rgs m (a :: xs)

def enumRgs : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, m => (List.range (m+1)).flatMap fun a =>
      (enumRgs n (max m (a+1))).map (List.cons a)

theorem enumRgs_sound {n m : Nat} {xs : List Nat} (h : xs ∈ enumRgs n m) :
    xs.length = n ∧ Rgs m xs := by
  induction n generalizing m xs with
  | zero =>
    have e : xs = [] := by simpa [enumRgs] using h
    subst xs
    exact ⟨rfl,Rgs.nil _⟩
  | succ n ih =>
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨l,hl,e⟩ := List.mem_map.mp hm
    subst xs
    obtain ⟨hL,hR⟩ := ih hl
    exact ⟨congrArg Nat.succ hL,Rgs.cons (Nat.le_of_lt_succ (List.mem_range.mp ha)) hR⟩

theorem enumRgs_complete {m : Nat} {xs : List Nat} (h : Rgs m xs) :
    xs ∈ enumRgs xs.length m := by
  induction h with
  | nil => exact List.mem_cons_self
  | @cons m a xs h _ ih =>
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le h),
      List.mem_map.mpr ⟨xs,ih,rfl⟩⟩

theorem enumRgs_exact {n m : Nat} {xs : List Nat} :
    xs ∈ enumRgs n m ↔ xs.length = n ∧ Rgs m xs := by
  refine ⟨enumRgs_sound,?_⟩
  rintro ⟨rfl,h⟩
  exact enumRgs_complete h

def allPartitions : List (List Nat) := enumRgs 8 0

theorem allPartitions_count : allPartitions.length = 4140 := by decide +kernel

open Lean in
run_cmd do
  for n in [``enumRgs_exact,``allPartitions_count] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.RestartSlots
