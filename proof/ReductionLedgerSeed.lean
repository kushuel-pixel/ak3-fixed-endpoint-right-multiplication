import PaddedReduction

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole CapSchedule Switch BandDeletion ScaffoldBands Surgery

theorem padded_row_step {ds : List Cell} (f g : FaceId ds) (ne : f≠g) (i : Place ds) :
    awayRotation f g (.inr i) =
      if i.1≠f ∧ i.1≠g then .inr (faceForward ds i) else .inr i := by
  have h (r : FaceId ds) :
      (Sum.inr i : Augmented ds)∈clock r ↔ i.1=r := by
    constructor
    · intro e
      obtain ⟨j,x⟩ := (clock_mem r _).mp e
      exact congrArg Sigma.fst (Sum.inr.inj x)
    · rcases i with ⟨a,z⟩
      intro eq
      subst r
      exact (clock_mem _ _).mpr ⟨z,rfl⟩
  split <;> rename_i h'
  · exact away_rotation_unchanged f g _ (fun a => h'.1 ((h f).mp a)) (fun a => h'.2 ((h g).mp a))
  · have hit : i.1=f ∨ i.1=g := by
      by_cases t : i.1=f
      · exact .inl t
      · by_cases v : i.1=g
        · exact .inr v
        · exact False.elim (h' ⟨t,v⟩)
    exact away_fixes ne _ (hit.imp (h f).mpr (h g).mpr)

theorem mate_keeps_used {D : Type} [DecidableEq D] {es : List (D×D)}
    (nd : (used es).Nodup) {d : D} (h : d∈used es) : bandPerm es d∈used es := by
  obtain ⟨⟨a,b⟩,p,eq|eq⟩ := used_mem.mp h
  · subst d
    rw [(partners _ nd a b p).1]
    exact used_mem.mpr ⟨(a,b),p,.inr rfl⟩
  · subst d
    rw [(partners _ nd a b p).2]
    exact used_mem.mpr ⟨(a,b),p,.inl rfl⟩

/-- Every retained original slot still has a signed mate at a
retained original slot. In particular a removed row or auxiliary
slot cannot acquire a coefficient entry in a future ledger. -/
theorem reduced_inner_partner {ds : List Cell} (f g : FaceId ds) (out : BandList ds)
    (nd : (used out).Nodup) (sg : Signed (exactLabel ds) out)
    (keep : ∀ i : Place ds, (Sum.inr i : Augmented ds)∈used out ↔ i.1≠f ∧ i.1≠g)
    (noAux : ∀ d : Surgery.Boundary ds × Bool, (Sum.inl d : Augmented ds)∉used out)
    (i : Place ds) (h : i.1≠f ∧ i.1≠g) :
    ∃ j : Place ds, bandPerm out (.inr i)=.inr j ∧ j.1≠f ∧ j.1≠g ∧
      Anchored.read j=reflected (Anchored.read i) := by
  have live := (keep i).mpr h
  have m := mate_keeps_used nd live
  have sign := sg (.inr i) live
  generalize e : bandPerm out (.inr i)=d at m sign ⊢
  rcases d with aux|j
  · exact False.elim (noAux aux m)
  · exact ⟨j,rfl,(keep j).mp m |>.1,(keep j).mp m |>.2,sign⟩

#print axioms padded_row_step
#print axioms reduced_inner_partner
end AK3.SSeven.FreeCap.ReducedPreparation
