import RestrictedMatching

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule Switch SlotPrune Surgery

theorem reduced_power {ds : List Cell} (f g : FaceId ds) (u : Slot f) (ne : f≠g)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (x : Outside (boxesOf f g u)) (n : Nat) :
    let r := prune (surgeryRotation f g u) (· ∉ nested (boxesOf f g u))
    ((r^n) x).val=((duel ds)^n) x.val := by
  let r := prune (surgeryRotation f g u) (· ∉ nested (boxesOf f g u))
  change ((r^n) x).val=((duel ds)^n) x.val
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply]
    exact (surviving_rotation f g u ne opp non ((r^n) x)).trans (congrArg (duel ds) ih)

/-- Reindexing does not split or merge any retained relator row.
The surviving row IDs are exactly the orbits on retained inner slots. -/
theorem reduced_rows_iff {ds : List Cell} (f g : FaceId ds) (u : Slot f) (ne : f≠g)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (x y : OldPlaces f g) :
    let r := prune (surgeryRotation f g u) (· ∉ nested (boxesOf f g u))
    r.SameCycle (bringSlot f g u opp non x) (bringSlot f g u opp non y) ↔ x.1=y.1 := by
  let r := prune (surgeryRotation f g u) (· ∉ nested (boxesOf f g u))
  let i := bringSlot f g u opp non x
  let j := bringSlot f g u opp non y
  change r.SameCycle i j ↔ _
  constructor
  · intro same
    obtain ⟨n,_,e⟩ := same.exists_pow_eq'
    have z := reduced_power f g u ne opp non i n
    change ((r^n) i).val = ((duel ds)^n) i.val at z
    rw [e] at z
    have h : (duel ds).SameCycle i.val j.val := ⟨n,by rw [zpow_natCast]; exact z.symm⟩
    change (duel ds).SameCycle (.inr (⟨x.1.val,x.2⟩ : Place ds)) (.inr ⟨y.1.val,y.2⟩) at h
    exact Subtype.ext ((same_face _ _).mp ((inner_cycles _ _ _ _).mp h))
  · intro same
    have h : (duel ds).SameCycle i.val j.val := by
      change (duel ds).SameCycle (.inr (⟨x.1.val,x.2⟩ : Place ds)) (.inr ⟨y.1.val,y.2⟩)
      exact (inner_cycles _ _ _ _).mpr ((same_face _ _).mpr (congrArg Subtype.val same))
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    refine ⟨n,by rw [zpow_natCast]; apply Subtype.ext; exact (reduced_power f g u ne opp non i n).trans e⟩

#print axioms reduced_rows_iff
end AK3.SSeven.FreeCap.ReducedPreparation
