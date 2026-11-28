import AK3SSevenCurvDartVertex

namespace AK3.SSeven.Curvature
open scoped BigOperators

def rayTape (f : Fin 2) : VC→RayTape := if f=0 then suppliedTape0 else suppliedTape1

theorem chart_index (f : Fin 2) (a : Corner) (H : supportedCorner a) (P : factorAt a=some f) :
    ∃ j, (rayTape f j).corner=a := by
  fin_cases f
  · exact corner_index0 a H P
  · exact corner_index1 a H P

theorem chart_residue (f : Fin 2) (j : VC) :
    (RayGraph f).residue j =
      Fin.ofNat 5 ((turnPower (rayTape f j).corner 0 % 5).toNat) := by
  have Q : (turnPower (rayTape f j).corner 0 % 5).toNat < 5 := by omega
  apply Fin.ext
  change ((RayGraph f).residue j).val=(turnPower (rayTape f j).corner 0 % 5).toNat % 5
  rw [Nat.mod_eq_of_lt Q]
  fin_cases f
  · exact residue_correct0 j
  · exact residue_correct1 j

theorem candidate_length_bound (f : Fin 2) (a b : Corner) (k : Nat)
    (ha : supportedCorner a) (hb : supportedCorner b)
    (pa : factorAt a=some f) (pb : factorAt b=some f) (C : InteriorCandidate a b k) :
    k<min (faceSize a) (faceSize b) ∧ k∈lengths a b := by
  have H : a=reverseRay b ∨ (fullTurn a b=false ∧
    ∀ n∈lengths a b, ∃ w, weightAt a b n=some w ∧ w≤6642) := by
    fin_cases f
    · exact actual_pair_bound0 a b ha hb pa pb
    · exact actual_pair_bound1 a b ha hb pa pb
  rcases H with h|⟨h,_⟩
  · exact False.elim (C.1 h)
  · exact candidate_of_noFull a b k C h

theorem literalRays_arc_of_length (D : VC→RayTape) (s : VC→Fin 5)
    (a b : VC) (k : Nat) (w : Int)
    (L : k∈lengths (D a).corner (D b).corner)
    (E : weightAt (D a).corner (D b).corner k=some w) :
    (b,w)∈(literalRays D s).arcs a := by
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_finRange b,List.mem_filterMap.mpr ⟨k,L,?_⟩⟩
  rw [E]
  rfl

theorem chart_step (f : Fin 2) (a b : VC) (k : Nat) (w : Int)
    (A : supportedCorner (rayTape f a).corner) (B : supportedCorner (rayTape f b).corner)
    (FA : factorAt (rayTape f a).corner=some f) (FB : factorAt (rayTape f b).corner=some f)
    (C : InteriorCandidate (rayTape f a).corner (rayTape f b).corner k)
    (E : weightAt (rayTape f a).corner (rayTape f b).corner k=some w) :
    (b,w)∈(RayGraph f).arcs a := by
  have L := (candidate_length_bound f _ _ _ A B FA FB C).2
  fin_cases f
  · exact literalRays_arc_of_length suppliedTape0 high0.residue a b k w L E
  · exact literalRays_arc_of_length suppliedTape1 high1.residue a b k w L E

/-- Input for the genuine local chart bridge: the geometric labelling and
the proof that each candidate compares the two actual face readings are
explicit fields. Neither of those fields is asserted for every diagram. -/
structure VertexChart (f : Fin 2) (n : Nat) where
  read : Fin n→Corner
  length : Fin n→Nat
  weight : Fin n→Int
  supported : ∀ i, supportedCorner (read i)
  same_factor : ∀ i, factorAt (read i)=some f
  interior_and_separation : ∀ i, InteriorCandidate (read i) (read (rayNext i)) (length i)
  weighted : ∀ i, weightAt (read i) (read (rayNext i)) (length i)=some (weight i)

noncomputable def VertexChart.code {f : Fin 2} {n : Nat} (V : VertexChart f n) (i : Fin n) : VC :=
  Classical.choose (chart_index f _ (V.supported i) (V.same_factor i))

theorem VertexChart.code_exact {f : Fin 2} {n : Nat} (V : VertexChart f n) (i : Fin n) :
    (rayTape f (V.code i)).corner=V.read i :=
  Classical.choose_spec (chart_index f _ (V.supported i) (V.same_factor i))

noncomputable def VertexChart.checkedWalk {f : Fin 2} {n : Nat} (V : VertexChart f n) :
    ClosedRayWalk (RayGraph f) n where
  corner := V.code
  weight := V.weight
  arc i := by
    apply chart_step f _ _ (V.length i) _
    · rw [V.code_exact]
      exact V.supported i
    · rw [V.code_exact]
      exact V.supported (rayNext i)
    · rw [V.code_exact]
      exact V.same_factor i
    · rw [V.code_exact]
      exact V.same_factor (rayNext i)
    · rw [V.code_exact,V.code_exact]
      exact V.interior_and_separation i
    · rw [V.code_exact,V.code_exact]
      exact V.weighted i

theorem VertexChart.checkedResidue {f : Fin 2} {n : Nat} (V : VertexChart f n) :
    V.checkedWalk.residueSum =
      ∑ i,Fin.ofNat 5 ((turnPower (V.read i) 0 % 5).toNat) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [show (RayGraph f).residue (V.checkedWalk.corner i)=(RayGraph f).residue (V.code i) from rfl,
      chart_residue,V.code_exact]

theorem ordinary_vertex_chart {f : Fin 2} {n : Nat} (V : VertexChart f n) (dn : 3≤n)
    (phase : (∑ i,Fin.ofNat 5 ((turnPower (V.read i) 0 % 5).toNat))=0) :
    (∑ i,V.weight i)≤10000*((n:Int)-2) := by
  have Q := ordinary_ray_walk_bound f n V.checkedWalk dn (V.checkedResidue.trans phase)
  exact Q

theorem exceptional_vertex_chart {f : Fin 2} {n : Nat} (V : VertexChart f n) :
    (∑ i,V.weight i)≤10000*(n:Int) :=
  exceptional_ray_walk_bound f n V.checkedWalk

end AK3.SSeven.Curvature
