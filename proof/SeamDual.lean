import SewnLocalEuler
import CloseBase

namespace AK3.SSeven.FreeCap.Seam
open Equiv BandDeletion BandOverlay ScaffoldBands SewnCount CapSchedule
variable {D : Type} [Finite D] [DecidableEq D]

omit [Finite D] in
theorem matching_square {tr : List (D×D)} (nd : (used tr).Nodup) :
    bandPerm tr * bandPerm tr = 1 := by
  ext d
  change bandPerm tr (bandPerm tr d)=d
  by_cases h : d∈used tr
  · obtain ⟨⟨a,b⟩,m,e|e⟩ := used_mem.mp h
    · subst d
      rw [(partners tr nd a b m).1,(partners tr nd a b m).2]
    · subst d
      rw [(partners tr nd a b m).2,(partners tr nd a b m).1]
  · rw [unused_band tr d h,unused_band tr d h]

omit [Finite D] in
private theorem comp_to_dual (p : Perm D) (tr : List (D×D)) {a b : D}
    (h : (comp (faces p tr) tr).r a b) : (comp p tr).r a b := by
  apply Quotient.exact
  apply closure_respects _ h
  intro x y e
  rcases e with e|e
  · subst y
    change cls p tr x=cls p tr (p (bandPerm tr x))
    exact (cls_product p tr tr (fun _ hr => hr) x).symm.trans (cls_rot p tr _)
  · exact cls_band p tr e

omit [Finite D] in
/-- Dualizing at the same exact matching exchanges vertex and face
cycles and preserves the components and Euler deficit. -/
theorem gap_dual (p : Perm D) {tr : List (D×D)} (nd : (used tr).Nodup) :
    gap (faces p tr) tr = gap p tr := by
  have inv : faces (faces p tr) tr=p := by
    unfold faces
    rw [mul_assoc,matching_square nd,mul_one]
  have ce : comp (faces p tr) tr = comp p tr := by
    ext a b
    constructor
    · exact comp_to_dual p tr
    · intro h
      apply comp_to_dual (faces p tr) tr
      rwa [inv]
  unfold gap Switch.deficit
  rw [inv,ce]
  omega

theorem actual_dual_base_zero (ds : List Cell) :
    gap (overlay (perimeter ds).formPerm (faceForward ds)) (baseBands ds)=0 := by
  rw [←base_faces ds]
  exact (gap_dual _ (base_unique ds)).trans (BaseZero.base_zero ds)

#print axioms gap_dual
#print axioms actual_dual_base_zero
end AK3.SSeven.FreeCap.Seam
