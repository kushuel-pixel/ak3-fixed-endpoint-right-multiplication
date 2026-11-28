import SurgeryReturn

namespace AK3.SSeven.FreeCap.Surgery
open AK3.SSeven.FreeCap.Vertex

def Paired (ps : Edges) (x y : Nat) : Prop :=
  (x,y)∈ps ∨ (y,x)∈ps

theorem paired_symm {ps : Edges} {x y : Nat} : Paired ps x y → Paired ps y x :=
  Or.symm

theorem paired_slots {ps : Edges} {x y : Nat} (h : Paired ps x y) :
    x∈slots ps ∧ y∈slots ps := by
  rcases h with h|h
  · exact ⟨List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩,
           List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩⟩
  · exact ⟨List.mem_flatMap.mpr ⟨(y,x),h,by simp⟩,
           List.mem_flatMap.mpr ⟨(y,x),h,by simp⟩⟩

theorem paired_exists {ps : Edges} {x : Nat} (h : x∈slots ps) : ∃ y, Paired ps x y := by
  obtain ⟨⟨a,b⟩,m,hs⟩ := List.mem_flatMap.mp h
  simp at hs
  rcases hs with rfl|rfl
  · exact ⟨b,Or.inl m⟩
  · exact ⟨a,Or.inr m⟩

theorem paired_distinct {n : Nat} {ps : Edges} (v : Valid n ps) {x y : Nat}
    (h : Paired ps x y) : x≠y := by
  rcases h with h|h
  · exact Nat.ne_of_lt (v _ h).1
  · exact (Nat.ne_of_lt (v _ h).1).symm

theorem paired_unique {ps : Edges} (nd : (slots ps).Nodup) :
    ∀ {x y z}, Paired ps x y → Paired ps x z → y=z := by
  induction ps with
  | nil => intro x y z h; simp [Paired] at h
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have hs : slots ((a,b)::ps) = a::b::slots ps := rfl
    rw [hs,List.nodup_cons,List.nodup_cons] at nd
    have local_split (x y : Nat) (h : Paired ((a,b)::ps) x y) :
        ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) ∨ Paired ps x y := by
      rcases h with h|h
      · rcases List.mem_cons.mp h with e|m
        · cases e; exact Or.inl (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inr (Or.inl m)
      · rcases List.mem_cons.mp h with e|m
        · cases e; exact Or.inl (Or.inr ⟨rfl,rfl⟩)
        · exact Or.inr (Or.inr m)
    have ban (x : Nat) : (x=a ∨ x=b) → x∈slots ps → False := by
      rintro (rfl|rfl) h
      · exact nd.1 (List.mem_cons_of_mem _ h)
      · exact nd.2.1 h
    intro x y z hy hz
    rcases local_split x y hy with e|e <;> rcases local_split x z hz with f|f
    · have diff : a≠b := fun eq => nd.1 (List.mem_cons.mpr (Or.inl eq))
      rcases e with ⟨ha,ha'⟩|⟨hb,hb'⟩ <;>
        rcases f with ⟨ja,ja'⟩|⟨jb,jb'⟩
      · exact ha'.trans ja'.symm
      · exact False.elim (diff (ha.symm.trans jb))
      · exact False.elim (diff (ja.symm.trans hb))
      · exact hb'.trans jb'.symm
    · exact False.elim (ban x (e.imp And.left And.left) (paired_slots f).1)
    · exact False.elim (ban x (f.imp And.left And.left) (paired_slots e).1)
    · exact ih nd.2.2 e f

theorem mate_ex {n : Nat} {ps : Edges} (cover : ∀ i, i∈slots ps ↔ i<n) (x : Fin n) :
    ∃ y : Fin n, Paired ps x.val y.val := by
  obtain ⟨y,h⟩ := paired_exists ((cover x.val).mpr x.isLt)
  exact ⟨⟨y,(cover y).mp (paired_slots h).2⟩,h⟩

noncomputable def mate {n : Nat} {ps : Edges} (cover : ∀ i, i∈slots ps ↔ i<n) (x : Fin n) :
    Fin n := Classical.choose (mate_ex cover x)

theorem mate_spec {n : Nat} {ps : Edges} (cover : ∀ i, i∈slots ps ↔ i<n) (x : Fin n) :
    Paired ps x.val (mate cover x).val := Classical.choose_spec (mate_ex cover x)

theorem mate_twice {n : Nat} {ps : Edges} (cover : ∀ i, i∈slots ps ↔ i<n)
    (nd : (slots ps).Nodup) (x : Fin n) : mate cover (mate cover x)=x :=
  Fin.ext (paired_unique nd (mate_spec cover (mate cover x)) (paired_symm (mate_spec cover x)))

#print axioms paired_unique
#print axioms mate_twice
end AK3.SSeven.FreeCap.Surgery
