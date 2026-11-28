import CornerBalance

namespace AK3.SSeven.FreeCap.LiteralCorners
open Equiv CoeffErasure
open AK3.SSeven.FreeCap.Region (chargeAt charge_append charge_cancel)
variable {G : Type}

abbrev CornerIndex (i : Sheet) := Fin (relator i).length

def cornerSyllable (i : Sheet) (j : CornerIndex i) : Syll := (relator i)[j.val]

/-- In the mirror spelling, corresponding coefficient blocks appear at
reversed indices; the literal letters of each block are inverted. -/
theorem mirrored_index (i : Sheet) (j : CornerIndex i) :
    (relator i).reverse[ j.rev.val ]'(by simpa using j.rev.isLt) = cornerSyllable i j := by
  rw [List.getElem_reverse]
  have h : (relator i).length-1-j.rev.val=j.val := by
    change (relator i).length-1-((relator i).length-(j.val+1))=j.val
    have s := j.isLt
    omega
  exact getElem_congr rfl h _

def pairedCornerEvents (i : Sheet) (gp gm : CornerIndex i → G) :
    List (G×ZMod 5) :=
  (List.finRange (relator i).length).flatMap fun j =>
    [(gp j,wordResidue (positive (cornerSyllable i j))),
     (gm j.rev,wordResidue (FreeGroup.invRev (positive (cornerSyllable i j))))]

/-- Local ledger rule: if the two occurrences in a mirrored pair have
been joined to the same gap, dropping both preserves charge at every gap.
No identification of actual dipole geometry is assumed by this result. -/
theorem paired_corner_zero (i : Sheet) (gp gm : CornerIndex i → G)
    (sameGap : ∀ j, gp j=gm j.rev) (r : G) :
    chargeAt r (pairedCornerEvents i gp gm)=0 := by
  let events (j : CornerIndex i) : List (G×ZMod 5) :=
    [(gp j,wordResidue (positive (cornerSyllable i j))),
     (gm j.rev,wordResidue (FreeGroup.invRev (positive (cornerSyllable i j))))]
  have local_zero (j : CornerIndex i) : chargeAt r (events j)=0 := by
    dsimp [events]
    rw [residue_reverse]
    exact charge_cancel _ _ _ (sameGap j) _
  have each_zero (l : List (CornerIndex i)) : chargeAt r (l.flatMap events)=0 := by
    induction l with
    | nil => simp [chargeAt]
    | cons j l ih => rw [List.flatMap_cons,charge_append,local_zero,ih,zero_add]
  exact each_zero _

theorem erasing_mirror_ledger (i : Sheet) (gp gm : CornerIndex i → G)
    (sameGap : ∀ j, gp j=gm j.rev) (remain : List (G×ZMod 5)) (r : G) :
    chargeAt r (remain ++ pairedCornerEvents i gp gm)=chargeAt r remain := by
  rw [charge_append,paired_corner_zero i gp gm sameGap,add_zero]

#print axioms mirrored_index
#print axioms erasing_mirror_ledger
end AK3.SSeven.FreeCap.LiteralCorners
