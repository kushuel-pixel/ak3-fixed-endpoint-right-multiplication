import LiteralBoundary

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv SewnCount Seam CoeffErasure
open Anchored (stable)
open scoped BigOperators

theorem opposite_literal_units {ds : List Cell} (h : InnerMatch ds) (i : Place ds)
    (a : rowHasStable i.1) (b : rowHasStable (h.mate i).1) :
    literalUnit (h.mate i) = -literalUnit i := by
  classical
  by_cases st : stable i
  · simp [literalUnit,st,(mate_keeps_stable h i).mpr st]
  · have m : ¬ stable (h.mate i) := fun e => st ((mate_keeps_stable h i).mp e)
    simp [literalUnit,st,m,a,b,mate_residue]

open scoped Classical in
/-- Deleting two opposite literal contributions in the same boundary
preserves the weight at every boundary. This does not assert that a
geometric dipole surgery puts those contributions in the same gap. -/
theorem remove_mirrored_pair_weight {ds : List Cell} {es : BandList ds}
    (i j : Place ds) (ne : i≠j) (same : boundaryOf es i=boundaryOf es j)
    (sign : literalUnit j = -literalUnit i) (b : Boundary ds es) :
    (∑ v : Place ds, if v=i ∨ v=j then 0
      else if boundaryOf es v=b then literalUnit v else 0) = weight es b := by
  classical
  let f (v : Place ds) : ZMod 5 := if boundaryOf es v=b then literalUnit v else 0
  have two : f i+f j=0 := by
    dsimp only [f]
    rw [←same,sign]
    split <;> simp
  have eq : (∑ v : Place ds, (if v=i ∨ v=j then f v else 0))=0 := by
    have point (v : Place ds) :
        (if v=i ∨ v=j then f v else 0) =
        (if v=i then f i else 0) + (if v=j then f j else 0) := by
      by_cases ei : v=i
      · subst v; simp [ne]
      · by_cases ej : v=j
        · subst v; simp [ei]
        · simp [ei,ej]
    rw [Finset.sum_congr rfl (fun x _ => point x),Finset.sum_add_distrib]
    simp [two]
  have split : (∑ v : Place ds, (if v=i ∨ v=j then 0 else f v)) +
      (∑ v : Place ds, (if v=i ∨ v=j then f v else 0)) = ∑ v : Place ds, f v := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split <;> simp_all
  rw [eq,add_zero] at split
  exact split

#print axioms remove_mirrored_pair_weight
end AK3.SSeven.FreeCap.SeamBoundary
