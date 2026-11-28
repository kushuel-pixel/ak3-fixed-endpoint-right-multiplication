import BoundaryWeight

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv BandOverlay BandDeletion CapSchedule SewnCount ScaffoldBands Seam Surgery
open Anchored (stable)

theorem coefficient_not_retained {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (i : Place ds) (non : ¬ stable i) :
    (Sum.inr i : Augmented ds) ∉ used (retained ds es) := by
  intro mem
  obtain ⟨⟨a,b⟩,hd,alt⟩ := used_mem.mp mem
  have both : (a,b)∈es ∧ stableBand ds (a,b)=true := List.mem_filter.mp hd
  have lab : (exactLabel ds a).1=1 := of_decide_eq_true both.2
  have rb : exactLabel ds b=reflected (exactLabel ds a) := by
    have h := sg a (used_mem.mpr ⟨(a,b),both.1,.inl rfl⟩)
    rwa [(partners es s.matching a b both.1).1] at h
  apply non
  change (exactLabel ds (.inr i)).1=1
  rcases alt with alt|alt
  · change (Sum.inr i : Augmented ds)=a at alt
    rwa [alt]
  · change (Sum.inr i : Augmented ds)=b at alt
    rwa [alt,rb]

theorem literal_interval_same_boundary {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (i : Place ds) (n : Nat) (ordinary : ∀ k<n, ¬stable ((faceForward ds ^ k) i)) :
    boundaryOf es i=boundaryOf es ((faceForward ds ^ n) i) := by
  have step : (faces (duel ds) (retained ds es) ^ n) (.inr i) =
    .inr ((faceForward ds ^ n) i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,
        ih (fun k hk => ordinary k (by omega))]
      have unused := coefficient_not_retained s sg _ (ordinary n (by omega))
      change duel ds (bandPerm (retained ds es) (.inr ((faceForward ds ^ n) i))) =
        .inr (faceForward ds ((faceForward ds ^ n) i))
      rw [unused_band _ _ unused,overlay_inner]
  exact Quotient.sound (show (faces (duel ds) (retained ds es)).SameCycle
    (.inr i) (.inr ((faceForward ds ^ n) i)) from ⟨n,by rw [zpow_natCast]; exact step⟩)

theorem charged_boundary_has_stable {ds : List Cell} {es : BandList ds}
    (s : Stage ds [] es) (sg : Signed (exactLabel ds) es)
    (b : Boundary ds es) (nz : weight es b≠0) :
    ∃ (i : Place ds) (n : Nat), boundaryOf es i=b ∧ ¬stable i ∧
      stable ((faceForward ds ^ n) i) ∧
      (∀ k<n, ¬stable ((faceForward ds ^ k) i)) ∧
      boundaryOf es ((faceForward ds ^ n) i)=b := by
  obtain ⟨i,eq,h,⟨k,v⟩⟩ := weight_has_literal b nz
  obtain ⟨n,st,ordinary,_⟩ := Seam.literal_gap_right_endpoint (fromStage s sg) i
    ⟨⟨i.1,k⟩,rfl,v⟩
  exact ⟨i,n,eq,h,st,ordinary,(literal_interval_same_boundary s sg i n ordinary).symm.trans eq⟩

#print axioms charged_boundary_has_stable
end AK3.SSeven.FreeCap.SeamBoundary
