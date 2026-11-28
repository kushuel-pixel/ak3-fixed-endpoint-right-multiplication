import LiteralMirrorSeal

namespace AK3.SSeven.FreeCap.ReducedPreparation
open Equiv SewnCount Scaffold LiteralMirror Seam BandOverlay Dipole SlotPrune Switch

abbrev boxesOf {ds : List Cell} (f g : FaceId ds) (u : Slot f) :=
  mirrorPackets (sideF f u) (sideG f g u) (literalPairs f g u)

theorem exact_removed_support {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (d : Augmented ds) :
    d∈nested (boxesOf f g u) ↔ d∈clock f ∨ d∈clock g := by
  have h := mirror_shape (sideF f u) (sideG f g u) (literalPairs f g u) non
  obtain ⟨c1,c2⟩ := literal_columns f g u opp
  change d∈nested (mirrorPackets _ _ _) ↔ _
  rw [h,c1,c2,List.append_assoc _ _ [sideG f g u]]
  rw [clock_cut,clock_cut]
  exact (List.mem_append).trans (or_congr
    (List.rotate_perm _ _).mem_iff (List.rotate_perm _ _).mem_iff)

theorem outside_inner_iff {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (i : Place ds) :
    (Sum.inr i : Augmented ds)∉nested (boxesOf f g u) ↔ i.1≠f ∧ i.1≠g := by
  rw [exact_removed_support f g u opp non,not_or]
  have named (r : FaceId ds) : (Sum.inr i : Augmented ds)∈clock r ↔ i.1=r := by
    constructor
    · intro h
      obtain ⟨v,c⟩ := (clock_mem r _).mp h
      exact congrArg Sigma.fst (Sum.inr.inj c)
    · rcases i with ⟨f,v⟩
      intro eq
      change f=r at eq
      subst r
      exact (clock_mem f _).mpr ⟨v,rfl⟩
  rw [named,named]

theorem away_rotation_unchanged {ds : List Cell} (f g : FaceId ds) (d : Augmented ds)
    (a : d∉clock f) (b : d∉clock g) : awayRotation f g d=duel ds d := by
  have e : ((clock f).formPerm*(clock g).formPerm) d=d := by
    rw [Perm.mul_apply,List.formPerm_apply_of_notMem b,List.formPerm_apply_of_notMem a]
  have r : ((clock f).formPerm*(clock g).formPerm)⁻¹ d=d := by
    apply ((clock f).formPerm*(clock g).formPerm).injective
    rw [e]
    simp
  unfold awayRotation
  rw [Perm.mul_apply,r]

/-- The final pruned rotation is exactly the old rotation on every
surviving slot, so all untouched rows retain their literal order. -/
theorem surviving_rotation {ds : List Cell} (f g : FaceId ds) (u : Slot f) (ne : f≠g)
    (opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f))
    (non : literalPairs f g u≠[]) (x : Outside (boxesOf f g u)) :
    (prune (surgeryRotation f g u) (· ∉ nested (boxesOf f g u)) x).val=duel ds x.val := by
  have fx : ∀ d∈nested (boxesOf f g u), awayRotation f g d=d :=
    fun d m => away_fixes ne d ((exact_removed_support f g u opp non d).mp m)
  have hx : ¬ (x.val∈clock f ∨ x.val∈clock g) :=
    fun e => x.property ((exact_removed_support f g u opp non x.val).mpr e)
  exact (original_outside_rotation (awayRotation f g) _ fx x).trans
    (away_rotation_unchanged f g _ (fun e => hx (.inl e)) (fun e => hx (.inr e)))

theorem literal_face_not_exception {ds : List Cell} (f : FaceId ds) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s) : Anchored.exceptionRow ds≠f := by
  intro h
  have L := literal_face_large i s
  rw [←hf,←h,Anchored.exception_read_inner] at L
  simp at L

theorem exception_survives {ds : List Cell} (f g : FaceId ds) (u : Slot f)
    (i : Sheet) (s : Bool) (hf : Anchored.rowWord f=faceWord i s)
    (hg : Anchored.rowWord g=faceWord i (!s)) :
    (Sum.inr (start (Anchored.exceptionRow ds)) : Augmented ds)∉nested (boxesOf f g u) := by
  have opp : Anchored.rowWord g=FreeGroup.invRev (Anchored.rowWord f) := by rw [hg,hf,switch_face]
  have non := actual_tasks_nonempty f g u i s hf hg
  exact (outside_inner_iff f g u opp non _).mpr
    ⟨literal_face_not_exception f i s hf,literal_face_not_exception g i (!s) hg⟩

#print axioms exact_removed_support
#print axioms surviving_rotation
#print axioms exception_survives
end AK3.SSeven.FreeCap.ReducedPreparation
