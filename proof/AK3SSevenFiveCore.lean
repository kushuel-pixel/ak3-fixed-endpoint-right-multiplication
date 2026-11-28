import AK3SSevenCurvEndpoints

namespace AK3.SSeven.Curvature

/-- One row of successors may list several edges to the same target.
The checker is sound without assuming uniqueness or simple cycles. -/
structure TurnGraph (V : Type) where
  arcs : V → List (V × ℤ)
  residue : V → Fin 5

structure FiveCycle {V : Type} (G : TurnGraph V) where
  vertex : Fin 5→V
  weight : Fin 5→ℤ
  edge : ∀ i, (vertex (i+1),weight i)∈G.arcs (vertex i)
  residue_zero : G.residue (vertex 0)+G.residue (vertex 1)+
    G.residue (vertex 2)+G.residue (vertex 3)+G.residue (vertex 4)=0

def FiveCycle.total {V : Type} {G : TurnGraph V} (C : FiveCycle G) : ℤ :=
  C.weight 0+C.weight 1+C.weight 2+C.weight 3+C.weight 4

def safe5At {V : Type} [DecidableEq V] (G : TurnGraph V) (bound : ℤ) (start : V) : Bool :=
  (G.arcs start).all (fun (a,w0)=>
  (G.arcs a).all (fun (b,w1)=>
  (G.arcs b).all (fun (c,w2)=>
  (G.arcs c).all (fun (d,w3)=>
  (G.arcs d).all (fun (e,w4)=>
    if e=start ∧ G.residue start+G.residue a+G.residue b+G.residue c+G.residue d=0
    then decide (w0+w1+w2+w3+w4≤bound) else true)))))

theorem safe5_sound {V : Type} [DecidableEq V] (G : TurnGraph V)
    (bound : ℤ) (C : FiveCycle G) (H : safe5At G bound (C.vertex 0)=true) :
    C.total≤bound := by
  unfold safe5At at H
  have e0 : (C.vertex 1,C.weight 0)∈G.arcs (C.vertex 0) := C.edge 0
  have t0 := List.all_eq_true.mp H _ e0
  have e1 : (C.vertex 2,C.weight 1)∈G.arcs (C.vertex 1) := C.edge 1
  have t1 := List.all_eq_true.mp t0 _ e1
  have e2 : (C.vertex 3,C.weight 2)∈G.arcs (C.vertex 2) := C.edge 2
  have t2 := List.all_eq_true.mp t1 _ e2
  have e3 : (C.vertex 4,C.weight 3)∈G.arcs (C.vertex 3) := C.edge 3
  have t3 := List.all_eq_true.mp t2 _ e3
  have e4 : (C.vertex 0,C.weight 4)∈G.arcs (C.vertex 4) := C.edge 4
  have t4 := List.all_eq_true.mp t3 _ e4
  change (if C.vertex 0=C.vertex 0 ∧ G.residue (C.vertex 0)+G.residue (C.vertex 1)+
      G.residue (C.vertex 2)+G.residue (C.vertex 3)+G.residue (C.vertex 4)=0
    then decide (C.total≤bound) else true)=true at t4
  have k : C.vertex 0=C.vertex 0 ∧ G.residue (C.vertex 0)+G.residue (C.vertex 1)+
      G.residue (C.vertex 2)+G.residue (C.vertex 3)+G.residue (C.vertex 4)=0 :=
    ⟨rfl,C.residue_zero⟩
  simp only [k] at t4
  exact of_decide_eq_true t4

theorem five_all_above_floor {V : Type} {G : TurnGraph V} (C : FiveCycle G)
    (H : 30000<C.total)
    (cap : ∀ i, C.weight i≤6642) : ∀ i, 3432<C.weight i := by
  have h0:=cap 0
  have h1:=cap 1
  have h2:=cap 2
  have h3:=cap 3
  have h4:=cap 4
  unfold FiveCycle.total at H
  intro i
  fin_cases i
  · change 3432<C.weight 0
    omega
  · change 3432<C.weight 1
    omega
  · change 3432<C.weight 2
    omega
  · change 3432<C.weight 3
    omega
  · change 3432<C.weight 4
    omega


theorem five_incident_cut {V : Type} {G : TurnGraph V} (C : FiveCycle G)
    (cap : ∀ i, C.weight i≤6642) (L R : ℤ)
    (budget : L+R+3*6642≤30000) (i : Fin 5)
    (I : C.weight (i-1)≤L) (O : C.weight i≤R) : C.total≤30000 := by
  have h0:=cap 0
  have h1:=cap 1
  have h2:=cap 2
  have h3:=cap 3
  have h4:=cap 4
  unfold FiveCycle.total
  fin_cases i
  · change C.weight 4≤L at I
    change C.weight 0≤R at O
    omega
  · change C.weight 0≤L at I
    change C.weight 1≤R at O
    omega
  · change C.weight 1≤L at I
    change C.weight 2≤R at O
    omega
  · change C.weight 2≤L at I
    change C.weight 3≤R at O
    omega
  · change C.weight 3≤L at I
    change C.weight 4≤R at O
    omega

def ContainsBad {V : Type} (G : TurnGraph V) (A : V→Prop) : Prop :=
  ∀ (C : FiveCycle G), 30000<C.total → ∀ i, A (C.vertex i)

/-- One local deletion. The degree-five occurrences may repeat;
only the selected incoming and outgoing edge positions are charged. -/
theorem deletion_preserves_bad {V : Type} (G : TurnGraph V) (A : V→Prop) (removed : V)
    (H : ContainsBad G A) (L R : ℤ) (budget : L+R+3*6642≤30000)
    (cap : ∀ v z w, (z,w)∈G.arcs v → w≤6642)
    (inward : ∀ v w, A v → (removed,w)∈G.arcs v → 3432<w → w≤L)
    (outward : ∀ v w, A v → (v,w)∈G.arcs removed → 3432<w → w≤R) :
    ContainsBad G (fun v=>A v ∧ v≠removed) := by
  intro C X i
  refine ⟨H C X i,?_⟩
  intro bad
  have B (j : Fin 5) : C.weight j≤6642 := cap _ _ _ (C.edge j)
  have F := five_all_above_floor C X B
  have inz : (removed,C.weight (i-1)) ∈ G.arcs (C.vertex (i-1)) := by
    have t := C.edge (i-1)
    have eq : (i-1)+1=i := by fin_cases i <;> decide +kernel
    rwa [eq,bad] at t
  have outz : (C.vertex (i+1),C.weight i)∈G.arcs removed := by
    simpa only [bad] using C.edge i
  exact (not_lt_of_ge (five_incident_cut C B L R budget i
    (inward _ _ (H C X (i-1)) inz (F (i-1)))
    (outward _ _ (H C X (i+1)) outz (F i)))) X

open Lean in
run_cmd do
  for n in [``safe5_sound,``five_all_above_floor,``five_incident_cut,``deletion_preserves_bad] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
