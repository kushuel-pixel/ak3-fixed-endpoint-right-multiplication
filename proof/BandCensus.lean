import FiberCensus

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv SewnCount Switch BandDeletion
variable {D : Type} [Finite D] (p : Perm D) (tr : List (D×D))

abbrev Components := Quotient (comp p tr)

def vTag : Orbits p → Components p tr :=
  Quotient.lift (cls p tr) (fun _ _ h => same_from_step (cls_rot p tr) h)

def eTag (j : Fin tr.length) : Components p tr :=
  cls p tr tr[j.val].1

omit [Finite D] in
theorem edge_same (j : Fin tr.length) : eTag p tr j=cls p tr tr[j.val].2 :=
  cls_band p tr (List.getElem_mem j.isLt)

variable [DecidableEq D]

def fTag : Orbits (faces p tr) → Components p tr :=
  Quotient.lift (cls p tr) (fun _ _ h => Quotient.sound (face_within p tr h))

noncomputable def pieceGap (k : Components p tr) : Int :=
  2 + (Nat.card (Fiber (eTag p tr) k) : Int) -
    Nat.card (Fiber (vTag p tr) k) - Nat.card (Fiber (fTag p tr) k)

theorem sum_pieceGap [Fintype (Components p tr)] :
    (∑ k : Components p tr, pieceGap p tr k)=gap p tr := by
  have ev := census (vTag p tr)
  have ee := census (eTag p tr)
  have ef := census (fTag p tr)
  rw [Nat.card_fin] at ee
  unfold pieceGap gap deficit
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Nat.cast_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have nc : Fintype.card (Components p tr) = Nat.card (Quotient (comp p tr)) :=
    Nat.card_eq_fintype_card.symm
  rw [nc,←ee,←ev,←ef]
  omega

/-- With the exact V/E/F partitions, the only remaining premise for
componentwise Euler equality is nonnegativity on each component. -/
theorem piece_gap_zero [Fintype (Components p tr)] (h : gap p tr=0)
    (positive : ∀ k, 0≤pieceGap p tr k) : ∀ k, pieceGap p tr k=0 :=
  nonnegative_zero (pieceGap p tr) positive ((sum_pieceGap p tr).trans h)

#print axioms edge_same
#print axioms sum_pieceGap
#print axioms piece_gap_zero
end AK3.SSeven.FreeCap.ComponentCensus
