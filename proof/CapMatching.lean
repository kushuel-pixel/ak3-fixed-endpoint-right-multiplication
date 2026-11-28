import CapEuler

namespace AK3.SSeven.FreeCap.Vertex

def slots (ps : Edges) : List Nat := ps.flatMap (fun p => [p.1,p.2])

theorem slots_insert (k : Nat) (ps : Edges) :
    slots (insert k ps)=k::(k+1)::(slots ps).map (shift k) := by
  simp only [slots,insert,List.flatMap_cons,List.cons_append,List.nil_append]
  congr 2
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append]
    rw [ih]

theorem shift_inj (k : Nat) : Function.Injective (shift k) := by
  intro a b eq
  unfold shift at eq
  split_ifs at eq <;> omega

theorem avoids_cut (k i : Nat) : shift k i ≠ k ∧ shift k i ≠ k+1 := by
  unfold shift; split <;> omega

theorem cap_no_repeat {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    (slots ps).Nodup := by
  induction h with
  | empty => simp [slots]
  | add pre tail g b _ ih =>
    simp only [slots_insert,List.nodup_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro m
      rcases List.mem_cons.mp m with e | m
      · omega
      · obtain ⟨i,_,e⟩ := List.mem_map.mp m
        exact (avoids_cut _ i).1 e
    · intro m
      obtain ⟨i,_,e⟩ := List.mem_map.mp m
      exact (avoids_cut _ i).2 e
    · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp ih).imp
        (fun g e => g (shift_inj pre.length e))

theorem cap_uses_every_side {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    ∀ i, i ∈ slots ps ↔ i < w.length := by
  induction h with
  | empty => simp [slots]
  | add pre tail g b _ ih =>
    intro i
    simp only [slots_insert,List.mem_cons,List.mem_map,List.length_append,List.length_cons]
    constructor
    · rintro (rfl | rfl | ⟨j,m,rfl⟩)
      · omega
      · omega
      · have hj := (ih j).mp m
        simp only [List.length_append] at hj
        unfold shift; split <;> omega
    · intro hi
      by_cases e : i = pre.length
      · exact Or.inl e
      by_cases e' : i = pre.length+1
      · exact Or.inr (Or.inl e')
      apply Or.inr ∘ Or.inr
      by_cases hle : i < pre.length
      · exact ⟨i,(ih i).mpr (by simp; omega),by simp [shift,hle]⟩
      · have hi' : ¬i-2<pre.length := by omega
        exact ⟨i-2,(ih _).mpr (by simp; omega),by simp [shift,hi']; omega⟩

theorem get_shift (pre tail : Word) (a d : Letter) (i : Nat) :
    (pre ++ a::d::tail)[shift pre.length i]? = (pre ++ tail)[i]? := by
  by_cases hi : i < pre.length
  · simp only [shift,ite_eq_left hi,List.getElem?_append_left hi]
  · have hp : pre.length ≤ i := by omega
    have hp' : pre.length ≤ i+2 := by omega
    have eq : i+2-pre.length = (i-pre.length)+2 := by omega
    simp only [shift,ite_eq_right hi,List.getElem?_append_right hp,List.getElem?_append_right hp',
      eq,Nat.add_succ,List.getElem?_cons_succ]

theorem cap_labels {w : Word} {ps : Edges} (h : ReductionCap w ps) :
    ∀ p ∈ ps, ∃ (g : Fin 2) (b : Bool),
      w[p.1]? = some (g,b) ∧ w[p.2]? = some (g,!b) := by
  induction h with
  | empty => simp
  | add pre tail g b _ ih =>
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · refine ⟨g,b,?_⟩
      have e0 := List.getElem?_append_right (l₁:=pre) (l₂:=(g,b)::(g,!b)::tail)
        (i:=pre.length) (le_refl _)
      have e1 := List.getElem?_append_right (l₁:=pre) (l₂:=(g,b)::(g,!b)::tail)
        (i:=pre.length+1) (Nat.le_succ _)
      have z : pre.length+1-pre.length=1 := by omega
      simp only [Nat.sub_self,List.getElem?_cons_zero] at e0
      simp only [z,List.getElem?_cons_succ,List.getElem?_cons_zero] at e1
      exact ⟨e0,e1⟩
    · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,s,h1,h2⟩ := ih q mq
      exact ⟨x,s,(get_shift ..).trans h1,(get_shift ..).trans h2⟩

#print axioms cap_no_repeat
#print axioms cap_uses_every_side
#print axioms cap_labels
end AK3.SSeven.FreeCap.Vertex
