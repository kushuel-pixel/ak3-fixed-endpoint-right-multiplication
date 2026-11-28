import AK3SSevenRank

namespace AK3.SSeven.Curvature

/-- An actual heavy interval may weigh less than the maximum on its
pair of corners. Domination, not exact equality, is sufficient for
the numerical obstruction. -/
theorem heavy_domination_sound {V : Type} (G sparse : TurnGraph V)
    (ph : G.residue=sparse.residue)
    (cap : ∀ v z w, (z,w)∈G.arcs v → w≤6642)
    (lift : ∀ v z w, (z,w)∈G.arcs v → 3432<w →
      ∃ W, w≤W ∧ (z,W)∈sparse.arcs v)
    (S : ∀ C : FiveCycle sparse, C.total≤30000)
    (C : FiveCycle G) : C.total≤30000 := by
  classical
  by_contra! F
  have Q := five_all_above_floor C F (fun i=>cap _ _ _ (C.edge i))
  have picks (i : Fin 5) := lift _ _ _ (C.edge i) (Q i)
  let B : FiveCycle sparse :=
    ⟨C.vertex,fun i=>Classical.choose (picks i),
      fun i=>(Classical.choose_spec (picks i)).2,
      by simpa only [←ph] using C.residue_zero⟩
  have W (i : Fin 5) : C.weight i≤B.weight i := (Classical.choose_spec (picks i)).1
  have w0:=W 0
  have w1:=W 1
  have w2:=W 2
  have w3:=W 3
  have w4:=W 4
  have z := S B
  unfold FiveCycle.total at z F
  omega

open Lean in
run_cmd do
  unless (← Lean.collectAxioms ``heavy_domination_sound).all
      (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError "Unexpected axioms in heavy_domination_sound"
end AK3.SSeven.Curvature
