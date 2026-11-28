import AK3SSevenCurvDiagram
import AK3SSevenHighAll
import AK3SSevenRayControls
import AK3SSevenCurvDomination
import AK3SSevenTwoPath

namespace AK3.SSeven.Curvature

theorem degree_five_from_dominance0 (G : TurnGraph (Fin 208))
    (ph : G.residue=high0.residue)
    (cap : ∀ v z w, (z,w)∈G.arcs v → w≤6642)
    (dom : ∀ v z w, (z,w)∈G.arcs v → 3432<w → ∃ W, w≤W ∧ (z,W)∈high0.arcs v)
    (C : FiveCycle G) : C.total≤30000 :=
  heavy_domination_sound G high0 ph cap dom high_degree_five0 C

theorem degree_five_from_dominance1 (G : TurnGraph (Fin 208))
    (ph : G.residue=high1.residue)
    (cap : ∀ v z w, (z,w)∈G.arcs v → w≤6642)
    (dom : ∀ v z w, (z,w)∈G.arcs v → 3432<w → ∃ W, w≤W ∧ (z,W)∈high1.arcs v)
    (C : FiveCycle G) : C.total≤30000 :=
  heavy_domination_sound G high1 ph cap dom high_degree_five1 C

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut log := ""
  for n in [``exact_face_mass,``short_face_mass,``ordinary_long_vertex,``exceptional_vertex,
      ``DiagramAccounting.face_total,``DiagramAccounting.vertex_total,``no_spherical_accounting,
      ``interval_end_sum,``endpoint_orientation_control,``literal_table_dimensions,
      ``literal_face_alignment,``literal_face_totals,``literal_face_strict,
      ``safe5_sound,``five_all_above_floor,``deletion_preserves_bad,``rank_sound,``heavy_domination_sound,
      ``tiny_degree_five0,``tiny_degree_five1,``upper_negative0,``upper_negative1,
      ``exact_high_edges0,``exact_high_edges1,``high_degree_five0,``high_degree_five1,
      ``degree_five_from_dominance0,``degree_five_from_dominance1,
      ``ray_control_0,``ray_control_1,``ray_control_2,``ray_control_3,``ray_control_4,``ray_control_5,
      ``join_three_sound,``join_four_sound] do
    let some t := env.find? n | throwError m!"Missing {n}"
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
    let r ← liftTermElabM do
      withOptions (fun o=>o.setBool `pp.fullNames true) do return toString (← Meta.ppExpr t.type)
    log := log ++ toString n ++ " :\n" ++ r ++ "\nAxioms: " ++ toString ax ++ "\n\n"
  liftIO <| IO.FS.writeFile "TERMINAL_TYPES_AND_AXIOMS.txt" log
end AK3.SSeven.Curvature
