import RegionCoverage
import Mathlib.Data.List.OfFn

namespace AK3.SSeven.FreeCap.FaceRegions
open Equiv Scaffold BandOverlay CapSchedule Surgery SewnCount

def faceRead (ds : List Cell) (f : FaceId ds) : Word :=
  letters (Blocks ds)[f.val]

noncomputable def regionReadings (ds : List Cell) (tr : List (Boundary ds×Boundary ds)) :
    List (FullRegions ds tr × Word) :=
  (List.finRange (Blocks ds).length).map (fun f => (innerRegion ds tr f,faceRead ds f))

theorem readings_exact (ds : List Cell) (tr : List (Boundary ds×Boundary ds)) :
    (regionReadings ds tr).map Prod.snd =
      ds.map (fun d => FreeGroup.invRev (signed d)) ++ [[c]] := by
  simp only [regionReadings,List.map_map,Function.comp_def,faceRead]
  rw [←List.ofFn_eq_map,List.ofFn_getElem_eq_map]
  exact inner_letters 0 ds

def exceptionFace (ds : List Cell) : FaceId ds := ⟨ds.length,by
  change ds.length < (inner 0 ds).length
  rw [inner_count]
  omega⟩

theorem exception_read (ds : List Cell) : faceRead ds (exceptionFace ds)=[c] := by
  have h := congrArg (fun l : List Word => l[ds.length]?) (inner_letters 0 ds)
  have lt : ds.length < (inner 0 ds).length := (exceptionFace ds).isLt
  rw [List.getElem?_map,List.getElem?_eq_getElem lt] at h
  have le : (ds.map (fun d => FreeGroup.invRev (signed d))).length ≤ ds.length := by simp
  rw [List.getElem?_append_right le] at h
  simp only [List.length_map,Nat.sub_self,List.getElem?_cons_zero] at h
  exact Option.some.inj h

theorem exception_region_exists (h : yQ=1) :
    ∃ (ds : List Cell) (tr : List (Boundary ds×Boundary ds))
      (all : (used tr).Perm (perimeter ds)),
      ∃ b, reducedFaceRegion ds tr all b = innerRegion ds tr (exceptionFace ds) ∧
          faceRead ds (exceptionFace ds)=[c] := by
  obtain ⟨ds,p,tr,safe,_,all,_⟩ := collapse_exterior_schedule h
  obtain ⟨b,e⟩ := original_face_has_pruned_boundary ds all safe (exceptionFace ds)
  exact ⟨ds,tr,all,b,e,exception_read ds⟩

open ComponentCensus SlotPrune BandDeletion in
theorem collapse_with_region_ledger (h : yQ=1) :
    ∃ (ds : List Cell) (tr : List (Boundary ds×Boundary ds))
      (all : (used tr).Perm (perimeter ds)),
      (∀ k : Components (actualRotation ds) (actualBands ds tr),
          pieceGap (actualRotation ds) (actualBands ds tr) k=0) ∧
      ((regionReadings ds tr).map Prod.snd =
        ds.map (fun d => FreeGroup.invRev (signed d)) ++ [[c]]) ∧
      (∀ f : FaceId ds, ∃ b, reducedFaceRegion ds tr all b=innerRegion ds tr f) ∧
      faceRead ds (exceptionFace ds)=[c] := by
  obtain ⟨ds,p,tr,safe,all,z⟩ := BaseZero.collapse_seam_zero h
  have pr := (actual_prune_gap ds (tr:=tr) all).trans z
  have g := (actual_gap ds tr all).trans pr
  refine ⟨ds,tr,all,all_pieces_zero (actualRotation ds) (actualBands ds tr)
      (actual_distinct ds all) g,readings_exact ds tr,?_,exception_read ds⟩
  intro f
  exact original_face_has_pruned_boundary ds all safe f

#print axioms readings_exact
#print axioms exception_region_exists
#print axioms collapse_with_region_ledger
end AK3.SSeven.FreeCap.FaceRegions
