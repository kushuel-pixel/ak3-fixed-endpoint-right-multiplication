import CornerRouting

namespace AK3.SSeven.FreeCap.LiteralCorners
open Equiv SewnCount SlotPrune BandDeletion CapSchedule BandOverlay Surgery CoeffErasure FaceRegions Incidence ComponentCensus
open AK3.SSeven.FreeCap.Region (chargeAt projectCharges)

noncomputable def cornerCoefficient (ds : List Cell) (tr : List (BPair ds))
    (i : Subtype (stablePort ds tr)) : ZMod 5 :=
  chargeAt (.inl i) (cornerEvents ds tr)

noncomputable def lostCoefficient (ds : List Cell) (tr : List (BPair ds))
    (b : Lost (keptFaces ds tr) (stablePort ds tr)) : ZMod 5 :=
  chargeAt (.inr b) (cornerEvents ds tr)

open scoped Classical in
theorem split_boundary_charge (ds : List Cell) (tr : List (BPair ds))
    [Fintype (Destination (keptFaces ds tr) (stablePort ds tr))]
    (o : LocalBoundary ds tr) :
    (∑ e : Destination (keptFaces ds tr) (stablePort ds tr),
        if destBoundary (keptFaces ds tr) (stablePort ds tr) e=o
        then chargeAt e (cornerEvents ds tr) else 0) =
      chargeAt o (boundaryEvents ds tr) := by
  rw [sum_charge_map,cornerEvents_exact]

theorem nonzero_hit_has_corner (ds : List Cell) (tr : List (BPair ds))
    (o : LocalBoundary ds tr) (nz : chargeAt o (boundaryEvents ds tr)≠0)
    (hit : Hits (keptFaces ds tr) (stablePort ds tr) o) :
    ∃ i : Subtype (stablePort ds tr), rep (keptFaces ds tr) i.val=o ∧
      cornerCoefficient ds tr i≠0 := by
  classical
  let := Fintype.ofFinite (Destination (keptFaces ds tr) (stablePort ds tr))
  have sum := split_boundary_charge ds tr o
  by_contra h
  apply nz
  rw [←sum]
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with eq
  · rcases e with i|b
    · have e : rep (keptFaces ds tr) i.val=o := eq
      exact Classical.not_not.mp (fun nonzero => h ⟨i,e,nonzero⟩)
    · have e : b.val = o := eq
      exact False.elim (b.property (e.symm ▸ hit))
  · rfl

/-- The previous exceptional component has the exact routed ledger.
The remaining alternative is whether its one charged boundary has a
stable corner at all; this theorem intentionally does not discard it. -/
theorem collapse_corner_ledger (h : yQ=1) :
    ∃ (ds : List Cell) (tr : List (BPair ds))
      (k : Components (verticesRotation ds) (StableSides ds tr))
      (o : LocalBoundary ds tr),
    pieceGap (verticesRotation ds) (StableSides ds tr) k=0 ∧
    fTag (verticesRotation ds) (StableSides ds tr) o=k ∧
    (∀ i : LocalBoundary ds tr, fTag (verticesRotation ds) (StableSides ds tr) i=k →
      i≠o → chargeAt i (boundaryEvents ds tr)=0) ∧
    ((∃ i : Subtype (stablePort ds tr),
        rep (keptFaces ds tr) i.val=o ∧ cornerCoefficient ds tr i≠0) ∨
      (¬Hits (keptFaces ds tr) (stablePort ds tr) o ∧ chargeAt o (boundaryEvents ds tr)≠0)) := by
  obtain ⟨ds,tr,k,o,ge,atK,nz,others⟩ := collapse_exception_component h
  refine ⟨ds,tr,k,o,ge,atK,others,?_⟩
  by_cases a : Hits (keptFaces ds tr) (stablePort ds tr) o
  · exact .inl (nonzero_hit_has_corner ds tr o nz a)
  · exact .inr ⟨a,nz⟩

#print axioms split_boundary_charge
#print axioms nonzero_hit_has_corner
#print axioms collapse_corner_ledger
end AK3.SSeven.FreeCap.LiteralCorners
