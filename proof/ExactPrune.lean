import SlotFaces

namespace AK3.SSeven.FreeCap.SlotPrune
open Equiv SewnCount CapSchedule BandOverlay BandDeletion ScaffoldBands Surgery

def extra (ds : List Cell) (d : Augmented ds) : Prop := ∃ b : Boundary ds, port b=d

noncomputable def portEquiv (ds : List Cell) : Boundary ds ≃ Subtype (extra ds) :=
  Equiv.ofBijective (fun b => ⟨port b,⟨b,rfl⟩⟩)
    ⟨fun a b eq => congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val eq)),by
      rintro ⟨_,b,rfl⟩
      exact ⟨b,Subtype.ext rfl⟩⟩

theorem portEquiv_val (ds : List Cell) (b : Boundary ds) :
    (portEquiv ds b).val=port b := rfl

theorem fixed_away (ds : List Cell) (a : Perm (Boundary ds)) (d : Augmented ds)
    (h : ¬extra ds d) : aug (1 : Perm (Original ds)) a d=d := by
  obtain ⟨q,rfl⟩ := addPorts.surjective d
  rcases q with x|b
  · simp only [aug_lift,Perm.one_apply]
  · exact False.elim (h ⟨b,rfl⟩)

theorem exact_retained_mates (ds : List Cell) {tr : List (Boundary ds×Boundary ds)}
    (all : (used tr).Perm (perimeter ds)) :
    bandPerm (bandPorts tr : List (Augmented ds×Augmented ds)) =
      aug (1 : Perm (Original ds)) (bandPerm tr) := by
  have nod := all.nodup_iff.mpr (List.nodup_finRange _)
  have eq : (bandPorts tr : List (Augmented ds×Augmented ds)) =
    onPairs (port : Boundary ds → Augmented ds) tr := rfl
  have nd' : (used (bandPorts tr : List (Augmented ds×Augmented ds))).Nodup := by
    rw [eq,used_onPairs,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact nod.imp (fun ne ep => ne (congrArg Prod.fst (Sum.inl.inj ep)))
  apply pointwise_band nd'
  · intro e em
    rw [eq] at em
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp em
    obtain ⟨u,v⟩ := partners tr nod a b m
    exact ⟨by rw [aug_port,u],by rw [aug_port,v]⟩
  · intro d notUsed
    apply fixed_away ds _ d
    rintro ⟨a,rfl⟩
    apply notUsed
    rw [eq,used_onPairs]
    have m : a ∈ perimeter ds := by simp [perimeter]
    exact List.mem_map.mpr ⟨a,all.mem_iff.mpr m,rfl⟩

noncomputable def mateOnPorts (ds : List Cell) (tr : List (Boundary ds×Boundary ds)) :
    Perm (Subtype (extra ds)) :=
  (portEquiv ds).symm.trans ((bandPerm tr).trans (portEquiv ds))

/-- For the exact post-erasure band list, both the vertex and face
orbits can be pruned and the new face permutation is still vertex
successor times edge opposite. -/
theorem exact_face_prune (ds : List Cell) {tr : List (Boundary ds×Boundary ds)}
    (all : (used tr).Perm (perimeter ds)) :
    prune (faces (verticesRotation ds) (bandPorts tr)) (extra ds) =
      prune (verticesRotation ds) (extra ds) * mateOnPorts ds tr := by
  unfold faces
  rw [exact_retained_mates ds all]
  apply prune_face
  · intro x
    obtain ⟨b,rfl⟩ := (portEquiv ds).surjective x
    simp only [mateOnPorts,Equiv.trans_apply,Equiv.symm_apply_apply,portEquiv_val,aug_port]
  · exact fixed_away ds _

#print axioms exact_retained_mates
#print axioms exact_face_prune
end AK3.SSeven.FreeCap.SlotPrune
