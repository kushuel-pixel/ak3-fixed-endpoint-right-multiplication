import CutMirror

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold CoeffErasure Surgery BandOverlay Seam

def clock {ds : List Cell} (f : FaceId ds) : List (Augmented ds) :=
  List.ofFn fun j : Slot f => .inr ⟨f,j⟩

@[simp] theorem clock_length {ds : List Cell} (f : FaceId ds) :
    (clock f).length=((Blocks ds)[f.val]).length := List.length_ofFn

theorem clock_mem {ds : List Cell} (f : FaceId ds) (d : Augmented ds) :
    d∈clock f ↔ ∃ j : Slot f, d=.inr ⟨f,j⟩ := by
  simp only [clock,List.mem_ofFn,eq_comm]

theorem clock_nd {ds : List Cell} (f : FaceId ds) : (clock f).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro a b e
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj e)).2

theorem clock_disjoint {ds : List Cell} {f g : FaceId ds} (ne : f≠g) :
    ∀ d, d∈clock f → d∉clock g := by
  intro d a b
  obtain ⟨i,rfl⟩ := (clock_mem f d).mp a
  obtain ⟨j,e⟩ := (clock_mem g _).mp b
  exact ne (congrArg Sigma.fst (Sum.inr.inj e))

theorem clock_labels {ds : List Cell} (f : FaceId ds) :
    (clock f).map (exactLabel ds) = Anchored.rowWord f := by
  apply List.ext_getElem
  · simp [width]
  · intro j h k
    rw [List.getElem_map]
    unfold clock
    rw [List.getElem_ofFn]
    exact Anchored.slot_read f ⟨j,by simpa [width] using k⟩

theorem clock_cut {ds : List Cell} (f : FaceId ds) (u : Slot f) :
    afterCut (clock f) u.val++[Sum.inr (⟨f,u⟩ : Place ds)] = (clock f).rotate (u.val+1) := by
  have h := cut_last (w := clock f) u.val (by simp)
  change afterCut (clock f) u.val++[Sum.inr (⟨f,u⟩ : Place ds)] = _
  convert h using 2
  simp [clock]

theorem cut_read {ds : List Cell} (f : FaceId ds) (j : Nat) :
    (afterCut (clock f) j).map (exactLabel ds)=afterCut (Anchored.rowWord f) j := by
  simp only [afterCut,List.map_dropLast,List.map_rotate,clock_labels]

theorem clock_step {ds : List Cell} (f : FaceId ds) (u : Slot f) :
    (clock f).formPerm (Sum.inr (⟨f,u⟩ : Place ds)) = duel ds (.inr ⟨f,u⟩) := by
  have h := List.formPerm_apply_getElem (clock f) (clock_nd f) u.val (by simp)
  rw [overlay_inner]
  change _ = Sum.inr (⟨f,finRotate ((Blocks ds)[f.val]).length u⟩ : Place ds)
  have eq : finRotate ((Blocks ds)[f.val]).length u = atSlot f (u.val+1) := by
    have := u.neZero
    apply Fin.ext
    rw [finRotate_apply]
    change (u+1 : Slot f).val = (u.val+1)%((Blocks ds)[f.val]).length
    simp [Fin.add_def,Nat.add_mod_mod]
  rw [eq]
  simpa [clock,atSlot] using h

theorem clock_cut_form {ds : List Cell} (f : FaceId ds) (u : Slot f) :
    (afterCut (clock f) u.val ++ [Sum.inr (⟨f,u⟩ : Place ds)]).formPerm=(clock f).formPerm := by
  rw [clock_cut,List.formPerm_rotate _ (clock_nd f)]

#print axioms clock_step
#print axioms cut_read
end AK3.SSeven.FreeCap.LiteralMirror
