import AK3SSevenFiveTinyAll

namespace AK3.SSeven.Curvature

private theorem minimum_in_list {V : Type} (cost : V→Nat) (l : List V) (N : l≠[]) :
    ∃ v∈l, ∀ x∈l, cost v≤cost x := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    by_cases Z : l=[]
    · subst l
      refine ⟨u,by simp,?_⟩
      intro x hx
      have E : x=u := List.mem_singleton.mp hx
      subst x
      exact le_rfl
    · obtain ⟨v,M,P⟩ := ih Z
      by_cases W : cost u≤cost v
      · refine ⟨u,List.mem_cons_self,?_⟩
        intro x X
        rcases List.mem_cons.mp X with rfl|X
        · exact le_rfl
        · exact W.trans (P x X)
      · refine ⟨v,List.mem_cons_of_mem _ M,?_⟩
        intro x X
        rcases List.mem_cons.mp X with rfl|X
        · omega
        · exact P x X

private theorem minimum5 (cost : Fin 5→Nat) : ∃ i, ∀ j, cost i≤cost j := by
  obtain ⟨i,_,H⟩ := minimum_in_list cost (List.finRange 5) (by decide)
  exact ⟨i,fun j=>H j (List.mem_finRange j)⟩

structure RankPlan (V W : Type) where
  rank : V→Nat
  keep : Nat
  inward : V→ℤ
  outward : V→ℤ
  crop : V→W

def RankPlan.checkNode {V W : Type} (P : RankPlan V W) (G : TurnGraph V) (T : TurnGraph W)
    (v : V) : Bool :=
  if P.rank v<P.keep then decide (P.inward v+P.outward v+3*6642≤30000)
  else decide (G.residue v=T.residue (P.crop v))

def RankPlan.checkEdge {V W : Type} [DecidableEq W] (P : RankPlan V W)
    (T : TurnGraph W) (v z : V) (w : ℤ) : Bool :=
  decide (w≤6642) &&
  (if P.rank v<P.keep ∧ P.rank v≤P.rank z then decide (w≤P.outward v) else true) &&
  (if P.rank z<P.keep ∧ P.rank z≤P.rank v then decide (w≤P.inward z) else true) &&
  (if P.keep≤P.rank v ∧ P.keep≤P.rank z then (T.arcs (P.crop v)).contains (P.crop z,w) else true)

def RankPlan.checkAt {V W : Type} [DecidableEq W]
    (P : RankPlan V W) (G : TurnGraph V) (T : TurnGraph W) (v : V) : Bool :=
  P.checkNode G T v && (G.arcs v).all (fun (z,w)=>P.checkEdge T v z w)

theorem rank_sound {V W : Type} [DecidableEq W]
    (P : RankPlan V W) (G : TurnGraph V) (T : TurnGraph W)
    (A : ∀ v, P.checkAt G T v=true) (small : ∀ C : FiveCycle T, C.total≤30000)
    (C : FiveCycle G) : C.total≤30000 := by
  by_contra! X
  have node (v : V) := (Bool.and_eq_true_iff.mp (A v)).1
  have edge {v z : V} {w : ℤ} (H : (z,w)∈G.arcs v) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (A v)).2 (z,w) H)
  have cap (i : Fin 5) : C.weight i≤6642 := by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (edge (C.edge i)).1).1).1
    exact of_decide_eq_true h
  obtain ⟨min, M⟩ := minimum5 (fun i=>P.rank (C.vertex i))
  have K : P.keep≤P.rank (C.vertex min) := by
    by_contra! K'
    have S := node (C.vertex min)
    unfold RankPlan.checkNode at S
    simp [K'] at S
    have prev : (min-1)+1=min := by fin_cases min <;> decide +kernel
    have eh := C.edge (min-1)
    rw [prev] at eh
    have I0 := (Bool.and_eq_true_iff.mp (edge eh).1).2
    have I : C.weight (min-1)≤P.inward (C.vertex min) := by
      have A := M (min-1)
      simp [K',A] at I0
      exact I0
    have O0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (edge (C.edge min)).1).1).2
    have O : C.weight min≤P.outward (C.vertex min) := by
      have A := M (min+1)
      simp [K',A] at O0
      exact O0
    exact (not_lt_of_ge (five_incident_cut C cap _ _ S min I O)) X
  have Q (i : Fin 5) : P.keep≤P.rank (C.vertex i) := K.trans (M i)
  have eq (i : Fin 5) : G.residue (C.vertex i)=T.residue (P.crop (C.vertex i)) := by
    have H := node (C.vertex i)
    unfold RankPlan.checkNode at H
    have N : ¬P.rank (C.vertex i)<P.keep := not_lt_of_ge (Q i)
    simpa [N] using H
  let out : FiveCycle T :=
    ⟨fun i=>P.crop (C.vertex i),C.weight,fun i=>by
       have H := (edge (C.edge i)).2
       simp [Q i,Q (i+1)] at H
       exact H,
      by simpa only [←eq 0,←eq 1,←eq 2,←eq 3,←eq 4] using C.residue_zero⟩
  exact (not_lt_of_ge (small out)) X

/-- To use a sparse heavy graph for a full turn graph, it suffices to
certify the global ray cap and coverage of edges strictly above the floor. -/
theorem heavy_cover_sound {V : Type} (G sparse : TurnGraph V)
    (ph : G.residue=sparse.residue)
    (cap : ∀ v z w, (z,w)∈G.arcs v → w≤6642)
    (lift : ∀ v z w, (z,w)∈G.arcs v → 3432<w → (z,w)∈sparse.arcs v)
    (S : ∀ C : FiveCycle sparse, C.total≤30000)
    (C : FiveCycle G) : C.total≤30000 := by
  by_contra! F
  have Q := five_all_above_floor C F (fun i=>cap _ _ _ (C.edge i))
  let out : FiveCycle sparse :=
    ⟨C.vertex,C.weight,fun i=>lift _ _ _ (C.edge i) (Q i),by
      simpa only [←ph] using C.residue_zero⟩
  exact (not_lt_of_ge (S out)) F

open Lean in
run_cmd do
  for n in [``minimum5,``rank_sound,``heavy_cover_sound] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
