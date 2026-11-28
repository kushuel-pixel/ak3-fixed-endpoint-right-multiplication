import AK3SSevenCurvCalAll

namespace AK3.SSeven.Curvature

theorem actual_cap_attained0 :
    12∈lengths (2,0,false) (2,12,false) ∧ weightAt (2,0,false) (2,12,false) 12=some 6642 := by
  decide +kernel

theorem actual_cap_attained1 :
    13∈lengths (2,1,false) (2,11,false) ∧ weightAt (2,1,false) (2,11,false) 13=some 6642 := by
  decide +kernel

/-- A candidate ray may initially reach the whole shorter face. The
calibration rules that out, and checks existence of both endpoint weights
for every remaining candidate with all interior syllables canceling. -/
def InteriorCandidate (a b : Corner) (k : Nat) : Prop :=
  a≠reverseRay b ∧ 1≤k ∧ k≤min (faceSize a) (faceSize b) ∧
  (List.range' 1 (k-1)).all (cancelsAt a b)=true

theorem candidate_of_noFull (a b : Corner) (k : Nat)
    (C : InteriorCandidate a b k) (S : fullTurn a b=false) :
    k < min (faceSize a) (faceSize b) ∧ k∈lengths a b := by
  obtain ⟨N,L,U,F⟩ := C
  have lt : k < min (faceSize a) (faceSize b) := by
    by_contra H
    have E : k=min (faceSize a) (faceSize b) := by omega
    unfold fullTurn at S
    rw [E] at F
    rw [S] at F
    contradiction
  refine ⟨lt,?_⟩
  simp only [lengths,ite_eq_right N,List.mem_filter]
  exact ⟨List.mem_range'.mpr ⟨k-1,by omega,by omega⟩,F⟩

theorem exact_candidate_ray0 (a b : Corner) (k : Nat) (ha : supportedCorner a)
    (hb : supportedCorner b) (pa : factorAt a=some 0) (pb : factorAt b=some 0)
    (C : InteriorCandidate a b k) :
    k < min (faceSize a) (faceSize b) ∧ ∃ w, weightAt a b k=some w ∧ w≤6642 := by
  rcases actual_pair_bound0 a b ha hb pa pb with N|⟨F,H⟩
  · exact False.elim (C.1 N)
  · obtain ⟨L,M⟩ := candidate_of_noFull a b k C F
    exact ⟨L,H k M⟩

theorem exact_candidate_ray1 (a b : Corner) (k : Nat) (ha : supportedCorner a)
    (hb : supportedCorner b) (pa : factorAt a=some 1) (pb : factorAt b=some 1)
    (C : InteriorCandidate a b k) :
    k < min (faceSize a) (faceSize b) ∧ ∃ w, weightAt a b k=some w ∧ w≤6642 := by
  rcases actual_pair_bound1 a b ha hb pa pb with N|⟨F,H⟩
  · exact False.elim (C.1 N)
  · obtain ⟨L,M⟩ := candidate_of_noFull a b k C F
    exact ⟨L,H k M⟩

/-- Turn graph with every admissible ray weight, not just the largest
weight on a corner pair. Both parallel edges and repeats are retained. -/
def literalRays (D : Fin 208 → RayTape) (s : Fin 208 → Fin 5) : TurnGraph (Fin 208) where
  residue := s
  arcs i := (List.finRange 208).flatMap fun j =>
    (lengths (D i).corner (D j).corner).filterMap fun n =>
      (weightAt (D i).corner (D j).corner n).map (fun w=>(j,w))

theorem literalRays_arc (D : Fin 208 → RayTape) (s : Fin 208 → Fin 5)
    (i j : Fin 208) (w : Int) (H : (j,w)∈(literalRays D s).arcs i) :
    ∃ n, n∈lengths (D i).corner (D j).corner ∧
        weightAt (D i).corner (D j).corner n=some w := by
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp H
  obtain ⟨n,N,P⟩ := List.mem_filterMap.mp hk
  cases E : weightAt (D i).corner (D k).corner n with
  | none => simp [E] at P
  | some v =>
    simp only [E,Option.map_some,Option.some.injEq,Prod.mk.injEq] at P
    obtain ⟨r,t⟩ := P
    subst k
    subst v
    exact ⟨n,N,E⟩

theorem literal_degree_five0 (C : FiveCycle (literalRays suppliedTape0 high0.residue)) :
    C.total≤30000 :=
  five_from_endpoint_rays0 _ C rfl (literalRays_arc _ _)

theorem literal_degree_five1 (C : FiveCycle (literalRays suppliedTape1 high1.residue)) :
    C.total≤30000 :=
  five_from_endpoint_rays1 _ C rfl (literalRays_arc _ _)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut log := ""
  for n in [``turnTape_eq,``weightTape_eq,``scanRay_sound,``ray_scan_spec,
      ``mem_allSupported,``matrixCheck_sound,``matrixBound,``calibratedCapDom,``calibratedWeight,
      ``exactCornerDomain0,``exactCornerDomain1,``corner_index0,``corner_index1,
      ``tapeOK0,``tapeOK1,``pairOK0,``pairOK1,``all_pairs_calibrated0,``all_pairs_calibrated1,
      ``residue_correct0,``residue_correct1,``actual_pair_bound0,``actual_pair_bound1,
      ``maximum_attained0,``maximum_attained1,``actual_cap_attained0,``actual_cap_attained1,
      ``five_from_endpoint_rays0,``five_from_endpoint_rays1,
      ``candidate_of_noFull,``exact_candidate_ray0,``exact_candidate_ray1,
      ``literalRays_arc,``literal_degree_five0,``literal_degree_five1] do
    let some t := env.find? n | throwError m!"Missing {n}"
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
    let r ← liftTermElabM do
      withOptions (fun o=>o.setBool `pp.fullNames true) do return toString (← Meta.ppExpr t.type)
    log := log ++ toString n ++ " :\n" ++ r ++ "\nAxioms: " ++ toString ax ++ "\n\n"
  liftIO <| IO.FS.writeFile "TERMINAL_TYPES_AND_AXIOMS.txt" log

end AK3.SSeven.Curvature
