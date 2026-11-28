import CapRun
import Mathlib.Data.List.OfFn

namespace AK3.SSeven.FreeCap.CapSchedule
open Equiv Surgery Scaffold Switch SewnCount

def perimeter (ds : List Cell) : List (Boundary ds) := List.finRange (outer 0 ds).length

def readOuter (ds : List Cell) (i : Boundary ds) : Letter := (embed ds i).val.letter

theorem perimeter_labels (ds : List Cell) :
    (perimeter ds).map (readOuter ds) = tape ds ++ [C] := by
  have e : (perimeter ds).map (readOuter ds) = letters (outer 0 ds) := by
    rw [perimeter,←List.ofFn_eq_map]
    change List.ofFn (fun i : Boundary ds => ((outer 0 ds)[i.val]).letter) =
      (outer 0 ds).map Dart.letter
    exact List.ofFn_getElem_eq_map _ _
  exact e.trans (outer_letters 0 ds)

theorem exterior_schedule {ds : List Cell} (r : FreeGroup.Red (tape ds ++ [C]) []) :
    ∃ (p : Equiv.Perm (Boundary ds)) (trace : List (Boundary ds × Boundary ds)),
      Safe (readOuter ds) (perimeter ds).formPerm p trace ∧
      2*trace.length=(outer 0 ds).length ∧ (used trace).Perm (perimeter ds) ∧
      Nat.card (Orbits p)=Nat.card (Orbits (perimeter ds).formPerm)+trace.length := by
  have red : FreeGroup.Red ((perimeter ds).map (readOuter ds)) [] := by
    rwa [perimeter_labels]
  obtain ⟨p,trace,h,e,u,count⟩ := safe_from_literal (perimeter ds) (List.nodup_finRange _) red
  exact ⟨p,trace,h,by simpa [perimeter] using e,u,count⟩

theorem collapse_exterior_schedule (h : yQ=1) :
    ∃ (ds : List Cell) (p : Equiv.Perm (Boundary ds))
      (trace : List (Boundary ds × Boundary ds)),
      Safe (readOuter ds) (perimeter ds).formPerm p trace ∧
      2*trace.length=(outer 0 ds).length ∧ (used trace).Perm (perimeter ds) ∧
      Nat.card (Orbits p)=Nat.card (Orbits (perimeter ds).formPerm)+trace.length := by
  obtain ⟨ds,r⟩ := collapse_cap h
  obtain ⟨p,trace,h,e,u,c⟩ := exterior_schedule (add_exception_letter r)
  exact ⟨ds,p,trace,h,e,u,c⟩

theorem exterior_deficit_same {ds : List Cell} {p : Equiv.Perm (Boundary ds)}
    {trace : List (Boundary ds × Boundary ds)}
    (h : Safe (readOuter ds) (perimeter ds).formPerm p trace) (V E C : Nat) :
    deficit V (E+trace.length) (Nat.card (Orbits p)) C =
      deficit V E (Nat.card (Orbits (perimeter ds).formPerm)) C := by
  rw [h.count]
  simp [deficit]
  omega

#print axioms collapse_exterior_schedule
#print axioms exterior_deficit_same
end AK3.SSeven.FreeCap.CapSchedule
