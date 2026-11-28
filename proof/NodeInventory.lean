import VertexLabels

namespace AK3.SSeven.FreeCap.BaseZero
open Equiv Scaffold BandOverlay BandDeletion SewnCount Surgery ScaffoldBands

def cellNodes (i : Nat) (d : Cell) : List Node :=
  (List.range' 1 d.stem.length).map (Node.atEdge (.stem i)) ++
    (List.range' 1 ((signed d).length-1)).map (Node.atEdge (.face i))

def nodes (i : Nat) : List Cell → List Node
  | [] => [.root]
  | d::ds => cellNodes i d ++ nodes (i+1) ds

theorem chain_targets (k : Kind) (j : Nat) (v : Nat → Node) (w : Word) :
    (chain k j v w).map Dart.target = (List.range' (j+1) w.length).map v := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    simp only [chain,List.map_cons,List.length_cons,List.range'_succ]
    rw [ih]

theorem cellNodes_kind (i : Nat) (d : Cell) (v : Node) (h : v∈cellNodes i d) :
    (∃ j, v=.atEdge (.stem i) j) ∨ (∃ j, v=.atEdge (.face i) j) := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨j,_,e⟩ := List.mem_map.mp h
    exact .inl ⟨j,e.symm⟩
  · obtain ⟨j,_,e⟩ := List.mem_map.mp h
    exact .inr ⟨j,e.symm⟩

def OwnerLower (i : Nat) : Node → Prop
  | .root => True
  | .atEdge (.stem j) _ | .atEdge (.face j) _ => i≤j
  | .atEdge .exceptional _ => False

theorem nodes_lower (i : Nat) (ds : List Cell) (v : Node) (h : v∈nodes i ds) :
    OwnerLower i v := by
  induction ds generalizing i with
  | nil =>
    have e : v=.root := by simpa [nodes] using h
    exact e.symm ▸ True.intro
  | cons d ds ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨j,rfl⟩|⟨j,rfl⟩ := cellNodes_kind i d v h <;> exact Nat.le_refl _
    · have e := ih (i+1) h
      cases v with
      | root => trivial
      | atEdge k t => cases k <;> simp [OwnerLower] at e ⊢ <;> omega

theorem cellNodes_unique (i : Nat) (d : Cell) : (cellNodes i d).Nodup := by
  unfold cellNodes
  rw [List.nodup_append]
  refine ⟨List.Nodup.map ?_ List.nodup_range',List.Nodup.map ?_ List.nodup_range',?_⟩
  · intro a b e; cases e; rfl
  · intro a b e; cases e; rfl
  · intro x hx y hy e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    cases e

theorem nodes_unique (i : Nat) (ds : List Cell) : (nodes i ds).Nodup := by
  induction ds generalizing i with
  | nil => simp [nodes]
  | cons d ds ih =>
    change (cellNodes i d ++ nodes (i+1) ds).Nodup
    refine List.nodup_append.mpr ⟨cellNodes_unique i d,ih (i+1),?_⟩
    intro x hx y hy e
    subst y
    have l := nodes_lower (i+1) ds x hy
    obtain ⟨j,rfl⟩|⟨j,rfl⟩ := cellNodes_kind i d x hx <;> simp [OwnerLower] at l

theorem nodes_count (i : Nat) (ds : List Cell) :
    (nodes i ds).length+ds.length=(core i ds).length := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    have e := ih (i+1)
    have h : 0<(signed d).length := List.length_pos_iff.mpr (signed_face_nonempty d)
    have a := congrArg List.length (chain_letters (.stem i) 0 (armNode i) d.stem)
    have b := congrArg List.length (chain_letters (.face i) 0
      (loopNode i d.stem.length (signed d).length) (signed d))
    simp only [letters,List.length_map] at a b
    simp only [nodes,cellNodes,List.length_append,List.length_cons,List.length_map,List.length_range',
      core,arm,rim,a,b]
    omega

theorem cellNodes_targets (i : Nat) (d : Cell) (v : Node) (m : v∈cellNodes i d) :
    ∃ a∈arm i d++rim i d, a.target=v := by
  apply List.mem_map.mp
  rw [List.map_append]
  rcases List.mem_append.mp m with h|h
  · apply List.mem_append_left
    rw [arm,chain_targets]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have p := List.mem_range'_1.mp hj
    exact List.mem_map.mpr ⟨j,hj,by simp [armNode,show j≠0 by omega]⟩
  · apply List.mem_append_right
    rw [rim,chain_targets]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have p := List.mem_range'_1.mp hj
    have hh : j∈List.range' 1 (signed d).length := List.mem_range'_1.mpr (by omega)
    exact List.mem_map.mpr ⟨j,hh,by simp [loopNode,show j≠0 by omega,
      show j≠(signed d).length by omega]⟩

theorem nodes_targets (i : Nat) (ds : List Cell) (v : Node) (h : v∈nodes i ds) :
    ∃ a∈core i ds, a.target=v := by
  induction ds generalizing i with
  | nil =>
    have e : v=.root := by simpa [nodes] using h
    exact ⟨exc,List.mem_cons_self,e.symm⟩
  | cons d ds ih =>
    rcases List.mem_append.mp h with p|p
    · obtain ⟨a,m,e⟩ := cellNodes_targets i d v p
      exact ⟨a,List.mem_append_left _ m,e⟩
    · obtain ⟨a,m,e⟩ := ih (i+1) p
      exact ⟨a,List.mem_append_right _ m,e⟩

#print axioms nodes_count
#print axioms nodes_unique
#print axioms nodes_targets
end AK3.SSeven.FreeCap.BaseZero
