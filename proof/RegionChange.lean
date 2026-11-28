import ActualComponents

namespace AK3.SSeven.FreeCap.FaceRegions
open Equiv SewnCount SlotPrune Switch
variable {D : Type} [Finite D]

def boundaryRegion (p b : Perm D) : Orbits p → Mix p b :=
  Quotient.lift (mrep p b) (fun _ _ h => Quot.sound (.inl h))

omit [Finite D] in
theorem deletion_same_region (p b : Perm D) (x : D) :
    mrep p b x = mrep p b ((p*b) x) := by
  have one : mrep p b x = mrep p b (b x) := Quot.sound (.inr rfl)
  have two : mrep p b (b x)=mrep p b (p (b x)) :=
    Quot.sound (.inl ⟨1,by simp⟩)
  exact one.trans two

def afterToBefore (p b : Perm D) : Mix (p*b) b → Mix p b :=
  Quot.lift (mrep p b) (by
    intro x y h
    rcases h with h|h
    · exact same_from_step (deletion_same_region p b) h
    · exact Quot.sound (.inr h))

/-- The region quotient remembers the sides joined by removed bands.
It is identical whether the face permutation is taken before or after
the deletion, with the same original slot representing each region. -/
def deletionRegionEquiv (p b : Perm D) (invol : b*b=1) : Mix (p*b) b ≃ Mix p b where
  toFun := afterToBefore p b
  invFun := Quot.lift (mrep (p*b) b) (by
    intro x y h
    rcases h with h|h
    · apply same_from_step _ h
      intro d
      have r := deletion_same_region (p*b) b d
      have e : (p*b)*b=p := by rw [mul_assoc,invol,mul_one]
      exact (congrArg (mrep (p*b) b) (show ((p*b)*b) d=p d by rw [e])) ▸ r
    · exact Quot.sound (.inr h))
  left_inv x := Quot.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun _ => rfl)

noncomputable def prunedRegion (p b : Perm D) (K : D → Prop) :
    Orbits (prune (p*b) K) → Mix (p*b) b :=
  Quotient.lift (fun x => mrep (p*b) b x.val)
    (fun x y h => Quot.sound (.inl ((project_same (p*b) K x y).mp h)))

#print axioms deletionRegionEquiv
#print axioms prunedRegion
end AK3.SSeven.FreeCap.FaceRegions
