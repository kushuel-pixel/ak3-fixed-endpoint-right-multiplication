import SurgeryMatching
import SurgeryLabels

namespace AK3.SSeven.FreeCap.Surgery
open AK3.SSeven.FreeCap.Vertex
open AK3.SSeven.FreeCap.Scaffold

abbrev Boundary (ds : List Cell) := Fin (outer 0 ds).length

def embed (ds : List Cell) (j : Boundary ds) : Occurrence 0 ds :=
  ⟨(outer 0 ds)[j.val],List.mem_append_left _ (List.getElem_mem j.isLt)⟩

theorem embed_inj (ds : List Cell) : Function.Injective (embed ds) := by
  intro a b h
  have nd : (outer 0 ds).Nodup :=
    (List.nodup_append.mp (dart_nodup 0 ds)).1
  apply Fin.ext
  exact (nd.getElem_inj).mp (congrArg Subtype.val h)

def OnBoundary (ds : List Cell) (x : Occurrence 0 ds) : Prop := ∃ j, embed ds j=x

theorem index_val {ds : List Cell} {x : Occurrence 0 ds} (hx : OnBoundary ds x) :
     embed ds (Classical.choose hx)=x :=
  Classical.choose_spec hx

theorem coverAt {ds : List Cell} {ps : Edges} (h : ReductionCap (tape ds ++ [C]) ps) :
    ∀ j, j∈slots ps ↔ j<(outer 0 ds).length := by
  have hl : (outer 0 ds).length=(tape ds ++ [C]).length := by
    simpa [letters] using congrArg List.length (outer_letters 0 ds)
  simpa only [hl] using cap_uses_every_side h

noncomputable def capStep {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (x : Occurrence 0 ds) : Occurrence 0 ds := by
  classical
  exact if hx : OnBoundary ds x then embed ds (mate (coverAt h) (Classical.choose hx)) else x

theorem capStep_emb {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (j : Boundary ds) :
    capStep h (embed ds j)=embed ds (mate (coverAt h) j) := by
  classical
  have hj : OnBoundary ds (embed ds j) := ⟨j,rfl⟩
  have idx : Classical.choose hj=j := embed_inj ds (index_val hj)
  unfold capStep
  rw [dite_eq_left hj,idx]

theorem capStep_not {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) {x : Occurrence 0 ds} (hx : ¬OnBoundary ds x) :
      capStep h x=x := by simp [capStep,hx]

theorem capStep_twice {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (x : Occurrence 0 ds) :
    capStep h (capStep h x)=x := by
  classical
  by_cases hx : OnBoundary ds x
  · obtain ⟨j,rfl⟩ := hx
    rw [capStep_emb,capStep_emb,mate_twice _ (cap_no_repeat h)]
  · rw [capStep_not h hx,capStep_not h hx]

theorem capStep_fixed {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) (x : Occurrence 0 ds) :
      ¬OnBoundary ds x ↔ capStep h x=x := by
  constructor
  · exact capStep_not h
  · intro eq hx
    obtain ⟨j,rfl⟩ := hx
    rw [capStep_emb] at eq
    have e := embed_inj ds eq
    exact paired_distinct (cap_valid h) (mate_spec (coverAt h) j) (congrArg Fin.val e.symm)

def reflected (l : Letter) : Letter := (l.1,!l.2)

theorem reflected_reflected (l : Letter) : reflected (reflected l)=l := by
  obtain ⟨g,b⟩ := l
  cases b <;> rfl

theorem actual_label {ds : List Cell} {ps : Edges} {j k : Boundary ds}
    (h : ReductionCap (tape ds ++ [C]) ps) (p : Paired ps j.val k.val) :
    (embed ds k).val.letter=reflected (embed ds j).val.letter := by
  have direct (a b : Boundary ds) (m : (a.val,b.val) ∈ ps) :
      (embed ds b).val.letter=reflected (embed ds a).val.letter := by
    obtain ⟨x,y,hx,hy,hl⟩ := pair_boundary_darts (i:=0) h _ m
    have ea : (embed ds a).val=x := by
      rw [List.getElem?_eq_getElem a.isLt] at hx
      exact Option.some.inj hx
    have eb : (embed ds b).val=y := by
      rw [List.getElem?_eq_getElem b.isLt] at hy
      exact Option.some.inj hy
    rw [ea,eb]
    exact Prod.ext hl.1.symm hl.2
  rcases p with m|m
  · exact direct j k m
  · have e := congrArg reflected (direct k j m)
    rw [reflected_reflected] at e
    exact e.symm

noncomputable def concreteWiring {ds : List Cell} {ps : Edges}
    (h : ReductionCap (tape ds ++ [C]) ps) : Wiring (Occurrence 0 ds) where
  original := scaffoldOpposite 0 ds
  cap := ⟨capStep h,capStep h,capStep_twice h,capStep_twice h⟩
  keep := fun x => ¬ OnBoundary ds x
  orig_inv := fun x => Subtype.ext x.val.flip_flip
  cap_inv := capStep_twice h
  cap_fixed := capStep_fixed h
  read := fun d => d.val.letter
  orig_read := by intro x; rfl
  cap_read := by
    classical
    intro x hx
    obtain ⟨j,rfl⟩ := Classical.not_not.mp hx
    change (capStep h (embed ds j)).val.letter=reflected (embed ds j).val.letter
    rw [capStep_emb]
    exact actual_label h (mate_spec (coverAt h) j)

#print axioms capStep_fixed
#print axioms actual_label
#print axioms concreteWiring
end AK3.SSeven.FreeCap.Surgery
