import ExactCharges

namespace AK3.SSeven.FreeCap.CoeffErasure
open Equiv BandOverlay BandDeletion CapSchedule Surgery ScaffoldBands FaceRegions ComponentCensus Scaffold
open AK3.SSeven.FreeCap.Region (chargeAt)

def wordResidue (w : Word) : ZMod 5 := (w.map residue).sum

theorem five_face_zero (d : Cell) (h : d.kind=none) :
    wordResidue (FreeGroup.invRev (signed d))=0 := by
  have h1 : wordResidue (FreeGroup.invRev (face none))=0 := by decide +kernel
  have h2 : wordResidue (face none)=0 := by decide +kernel
  cases hd : d.sign
  · simpa only [signed,hd,Bool.false_eq_true,ite_false,h,FreeGroup.invRev_invRev] using h2
  · simpa [signed,hd,h] using h1

theorem survives_as_region (ds : List Cell) (tr : List (BPair ds))
    (all : (used tr).Perm (perimeter ds)) :
    GlobalRegion ds tr = Components (keptFaces ds tr) (deleted ds tr) :=
  congrArg Quotient (exact_global_regions ds all)

open scoped Classical in
theorem collapse_stable_region_ledger (hy : yQ=1) :
    ∃ (ds : List Cell) (tr : List (BPair ds)),
      (used tr).Perm (perimeter ds) ∧
      gap (verticesRotation ds) (bandPorts (keepStable ds tr))=0 ∧
      GlobalRegion ds tr = Components (keptFaces ds tr) (deleted ds tr) ∧
      faceRead ds (exceptionFace ds)=[c] ∧
      ∀ r : GlobalRegion ds tr,
        chargeAt r ([(markedRegion ds tr,1)]++coefficientEvents ds tr) =
          if r=markedRegion ds tr then (1:ZMod 5) else 0 := by
  obtain ⟨ds,p,tr,safe,all,z⟩ := BaseZero.collapse_seam_zero hy
  exact ⟨ds,tr,all,stable_gap ds all z,survives_as_region ds tr all,exception_read ds,
    marked_charge_after_erasure ds safe⟩

theorem stable_pieces_zero (ds : List Cell) {tr : List (BPair ds)}
    (all : (used tr).Perm (perimeter ds))
    (base_zero : gap (verticesRotation ds) (bandPorts tr)=0) :
    ∀ k : Components (verticesRotation ds) (bandPorts (keepStable ds tr)),
      pieceGap (verticesRotation ds) (bandPorts (keepStable ds tr)) k=0 := by
  have nd := (List.nodup_append.mp (show (used (baseBands ds) ++ used (bandPorts tr)).Nodup from
    used_append _ _ ▸ augmented_distinct ds all)).2.1
  exact all_pieces_zero _ _
    (((stable_sublist ds tr).flatMap (fun e => [e.1,e.2])).nodup nd)
    (stable_gap ds all base_zero)

#print axioms five_face_zero
#print axioms collapse_stable_region_ledger
#print axioms stable_pieces_zero
end AK3.SSeven.FreeCap.CoeffErasure
