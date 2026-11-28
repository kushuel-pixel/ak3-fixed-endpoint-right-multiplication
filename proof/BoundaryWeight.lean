import RegionWeight

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam
open Anchored (stable)
open scoped BigOperators

abbrev boundaryOf {ds : List Cell} (es : BandList ds) (i : Place ds) : Boundary ds es :=
  Quotient.mk _ (.inr i)

noncomputable def weight {ds : List Cell} (es : BandList ds) (b : Boundary ds es) : ZMod 5 := by
  classical
  exact ∑ i : Place ds, if boundaryOf es i=b then literalUnit i else 0

open scoped Classical in
theorem boundary_balance {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es) [Fintype (Boundary ds es)]
    (r : Region ds es) :
    (∑ b : Boundary ds es, if regionTag s b=r then weight es b else 0) =
      if r=marked es then (-1 : ZMod 5) else 0 := by
  classical
  have eq : (∑ b : Boundary ds es, if regionTag s b=r then weight es b else 0) =
      ∑ i : Place ds, if tag es i=r then literalUnit i else 0 := by
    unfold weight
    simp only [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (boundaryOf es i)]
    · change (if tag es i=r then (if boundaryOf es i=boundaryOf es i then literalUnit i else 0) else 0) = _
      simp
    · intro b _ ne
      simp [ne.symm]
    · simp
  exact eq.trans (region_balance s sg r)

theorem weight_has_literal {ds : List Cell} {es : BandList ds} (b : Boundary ds es)
    (nz : weight es b≠0) :
    ∃ i : Place ds, boundaryOf es i=b ∧ ¬stable i ∧ rowHasStable i.1 := by
  classical
  by_contra! no
  apply nz
  apply Finset.sum_eq_zero
  intro i _
  have no' : ¬(¬ stable i ∧ rowHasStable i.1) ∨ boundaryOf es i≠b := by
    by_cases eq : boundaryOf es i=b
    · exact .inl (fun s => no i eq s.1 s.2)
    · exact .inr eq
  rcases no' with h|h <;> simp [literalUnit,h]

#print axioms boundary_balance
#print axioms weight_has_literal
end AK3.SSeven.FreeCap.SeamBoundary
