import AnchoredFaces

namespace AK3.SSeven.FreeCap.Anchored
open Equiv SewnCount Vertex Scaffold CoeffErasure Surgery
open scoped BigOperators

private theorem sum_get (w : List (ZMod 5)) :
    (∑ i : Fin w.length, w[i.val]) = w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change (∑ i : Fin (w.length+1), (a::w)[i.val]) = _
    rw [Fin.sum_univ_succ]
    simp [ih]

theorem row_residue_sum {ds : List Cell} (f : FaceId ds) :
    (∑ i : Slot f, residue (read ⟨f,i⟩)) = wordResidue (rowWord f) := by
  unfold wordResidue
  let L := (rowWord f).map residue
  have hlen : L.length=((Blocks ds)[f.val]).length := by simp [L,rowWord,letters]
  have H := Fintype.sum_equiv (finCongr hlen)
    (fun i : Fin L.length => L[i.val]) (fun i : Slot f => residue (read ⟨f,i⟩))
    (by intro i; simp [L,slot_read])
  rw [←H,sum_get]

theorem residue_mate {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Place ds) :
    residue (read (opposite h p)) = -residue (read p) := by
  rw [read_mate]
  cases hp : (read p).2 <;> simp [reflected,residue,hp]

/-- No union of original faces closed under gluing and containing the
exceptional face can consist entirely of coefficient-only faces. -/
theorem closed_faces_hit_stable {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (P : FaceId ds → Prop)
    (ex : P (exceptionRow ds))
    (closed : ∀ p, P p.1 → P (opposite h p).1) :
    ∃ p : Place ds, P p.1 ∧ stable p := by
  classical
  let W : Place ds → ZMod 5 := fun p => if P p.1 then residue (read p) else 0
  have same : ∀ p, P (opposite h p).1 ↔ P p.1 := fun p =>
    ⟨fun hp => by simpa only [opposite_twice] using closed (opposite h p) hp,closed p⟩
  have anti (p : Place ds) : W (opposite h p) = -W p := by
    by_cases hp : P p.1 <;> simp [W,same,residue_mate,hp]
  have paired : (∑ p : Place ds, W p) = -(∑ p : Place ds, W p) := by
    calc
      _ = ∑ p : Place ds, W (opposite h p) :=
        (Fintype.sum_equiv (opposite h) _ _ (fun _ => rfl)).symm
      _ = _ := by simp only [anti,Finset.sum_neg_distrib]
  by_contra! no
  have total : (∑ p : Place ds, W p) = 1 := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ f : FaceId ds, (if P f then wordResidue (rowWord f) else 0) := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : P f <;> simp [W,hf,row_residue_sum]
      _ = _ := by
        rw [Finset.sum_eq_single (exceptionRow ds)]
        · simp [ex,exception_read_inner,wordResidue,residue,c]
        · intro f _ neq
          by_cases hf : P f
          · simp only [ite_eq_left hf]
            exact unhit_row_zero f neq (fun i => no ⟨f,i⟩ hf)
          · simp [hf]
        · simp
  rw [total] at paired
  exact (by decide : (1 : ZMod 5) ≠ -1) paired

def faceLink {ds : List Cell} {ps : Edges} (h : ReductionCap (tape ds ++ [C]) ps)
    (a b : FaceId ds) : Prop := ∃ p : Place ds, p.1=a ∧ (opposite h p).1=b

def exceptionalComponent {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (f : FaceId ds) : Prop :=
  Relation.EqvGen (faceLink h) (exceptionRow ds) f

theorem exception_component_hits {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) :
    ∃ p : Place ds, exceptionalComponent h p.1 ∧ stable p := by
  apply closed_faces_hit_stable h (exceptionalComponent h) (.refl _)
  intro p hp
  exact .trans _ _ _ hp (.rel _ _ ⟨p,rfl,rfl⟩)

theorem collapse_has_anchored_stable_component (hy : yQ=1) :
    ∃ (ds : List Cell) (ps : Edges) (h : ReductionCap (tape ds ++ [C]) ps)
      (p : Place ds), exceptionalComponent h p.1 ∧ stable p := by
  obtain ⟨ds,ps,cap⟩ := collapse_polygon (h := hy)
  obtain ⟨p,a,b⟩ := exception_component_hits cap.1
  exact ⟨ds,ps,cap.1,p,a,b⟩

#print axioms closed_faces_hit_stable
#print axioms collapse_has_anchored_stable_component
end AK3.SSeven.FreeCap.Anchored
