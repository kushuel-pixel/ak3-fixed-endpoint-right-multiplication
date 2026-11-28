import SurgerySeal

namespace AK3.SSeven.FreeCap.SewnCount
open Scaffold Surgery

abbrev Blocks (ds : List Cell) := inner 0 ds
abbrev FaceId (ds : List Cell) := Fin (Blocks ds).length
abbrev Slot {ds : List Cell} (f : FaceId ds) :=
  Fin ((Blocks ds)[f.val]).length
abbrev Place (ds : List Cell) := Σ f : FaceId ds, Slot f

def fromPlace (ds : List Cell) (p : Place ds) : InnerDart ds :=
  ⟨((Blocks ds)[p.1.val])[p.2.val], List.mem_flatten.mpr
      ⟨_,List.getElem_mem p.1.isLt,List.getElem_mem p.2.isLt⟩⟩

theorem blocks_nodup (ds : List Cell) : ((Blocks ds).flatten).Nodup :=
  (List.nodup_append.mp (dart_nodup 0 ds)).2.1

theorem fromPlace_injective (ds : List Cell) : Function.Injective (fromPlace ds) := by
  intro ⟨a,i⟩ ⟨b,j⟩ e
  have he := congrArg (fun d : InnerDart ds => d.val) e
  have sep := List.pairwise_flatten.mp (List.nodup_iff_pairwise_ne.mp (blocks_nodup ds))
  have hd := List.pairwise_iff_getElem.mp sep.2
  have ab : a=b := by
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with lt|eq|gt
    · exact False.elim (hd a.val b.val a.isLt b.isLt lt _ (List.getElem_mem i.isLt)
        _ (List.getElem_mem j.isLt) he)
    · exact eq
    · exact False.elim (hd b.val a.val b.isLt a.isLt gt _ (List.getElem_mem j.isLt)
        _ (List.getElem_mem i.isLt) he.symm)
  subst b
  have ij : i=j := Fin.ext (List.Nodup.eq_of_getElem_eq
    (sep.1 _ (List.getElem_mem a.isLt)) i.isLt j.isLt he)
  rw [ij]

theorem fromPlace_surjective (ds : List Cell) : Function.Surjective (fromPlace ds) := by
  intro x
  obtain ⟨row,hr,hx⟩ := List.mem_flatten.mp x.property
  obtain ⟨f,hf,ef⟩ := List.mem_iff_getElem.mp hr
  subst row
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hx
  exact ⟨⟨⟨f,hf⟩,⟨j,hj⟩⟩,Subtype.ext ej⟩

noncomputable def placeEquiv (ds : List Cell) : Place ds ≃ InnerDart ds :=
  Equiv.ofBijective (fromPlace ds) ⟨fromPlace_injective ds,fromPlace_surjective ds⟩

theorem face_nonempty {ds : List Cell} (f : FaceId ds) : 0<((Blocks ds)[f.val]).length :=
  List.length_pos_iff.mpr (inner_nonempty 0 ds _ (List.getElem_mem f.isLt))

#print axioms placeEquiv
#print axioms face_nonempty
end AK3.SSeven.FreeCap.SewnCount
