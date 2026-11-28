import Mathlib.Algebra.BigOperators.Fin
import AK3SSevenCurvHotThreeComplete0
import AK3SSevenCurvHotThreeComplete1

namespace AK3.SSeven.Curvature
open scoped BigOperators

def RayGraph (f : Fin 2) : TurnGraph VC :=
  if f=0 then literalRays suppliedTape0 high0.residue
  else literalRays suppliedTape1 high1.residue

def rayNext {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

structure ClosedRayWalk (G : TurnGraph VC) (n : Nat) where
  corner : Fin n→VC
  weight : Fin n→Int
  arc : ∀ i, (corner (rayNext i),weight i)∈G.arcs (corner i)

def ClosedRayWalk.total {G : TurnGraph VC} {n : Nat} (C : ClosedRayWalk G n) : Int :=
  ∑ i,C.weight i

def ClosedRayWalk.residueSum {G : TurnGraph VC} {n : Nat} (C : ClosedRayWalk G n) : Fin 5 :=
  ∑ i,G.residue (C.corner i)

private theorem cap0 (a b : VC) (w : Int)
    (H : (b,w)∈(literalRays suppliedTape0 high0.residue).arcs a) : w≤6642 := by
  obtain ⟨k,E,F⟩ := literalRays_arc _ _ _ _ _ H
  obtain ⟨W,_,L,U,_⟩ := calibratedWeight _ _ _ _ _ _ _ _ tapeOK0 (pairOK0 a b) E F
  exact L.trans U

private theorem cap1 (a b : VC) (w : Int)
    (H : (b,w)∈(literalRays suppliedTape1 high1.residue).arcs a) : w≤6642 := by
  obtain ⟨k,E,F⟩ := literalRays_arc _ _ _ _ _ H
  obtain ⟨W,_,L,U,_⟩ := calibratedWeight _ _ _ _ _ _ _ _ tapeOK1 (pairOK1 a b) E F
  exact L.trans U

theorem rayGraph_cap (f : Fin 2) (a b : VC) (w : Int)
    (H : (b,w)∈(RayGraph f).arcs a) : w≤6642 := by
  fin_cases f
  · exact cap0 a b w H
  · exact cap1 a b w H

theorem three_limit (f : Fin 2) (C : ClosedRayWalk (RayGraph f) 3)
    (R : C.residueSum=0) : C.total≤10000 := by
  have S := R
  simp only [ClosedRayWalk.residueSum,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at S
  have W : (RayGraph f).residue (C.corner 0)+(RayGraph f).residue (C.corner 1)+
      (RayGraph f).residue (C.corner 2)=0 := by
    rw [add_assoc]
    exact S
  have H : C.weight 0+C.weight 1+C.weight 2≤10000 := by
    fin_cases f
    · exact actual_endpoint_three0 _ _ _ _ _ _ (C.arc 0) (C.arc 1) (C.arc 2) W
    · exact actual_endpoint_three1 _ _ _ _ _ _ (C.arc 0) (C.arc 1) (C.arc 2) W
  simp only [ClosedRayWalk.total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rw [←add_assoc]
  exact H

theorem four_limit (f : Fin 2) (C : ClosedRayWalk (RayGraph f) 4)
    (R : C.residueSum=0) : C.total≤20000 := by
  have S := R
  simp only [ClosedRayWalk.residueSum,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at S
  have W : (RayGraph f).residue (C.corner 0)+(RayGraph f).residue (C.corner 1)+
      (RayGraph f).residue (C.corner 2)+(RayGraph f).residue (C.corner 3)=0 := by
    simp only [add_assoc]
    exact S
  have H : C.weight 0+C.weight 1+C.weight 2+C.weight 3≤20000 := by
    fin_cases f
    · exact actual_endpoint_four0 _ _ _ _ _ _ _ _ (C.arc 0) (C.arc 1) (C.arc 2) (C.arc 3) W
    · exact actual_endpoint_four1 _ _ _ _ _ _ _ _ (C.arc 0) (C.arc 1) (C.arc 2) (C.arc 3) W
  simp only [ClosedRayWalk.total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change C.weight 0+(C.weight 1+(C.weight 2+C.weight 3))≤20000
  simpa only [add_assoc] using H

theorem five_limit (f : Fin 2) (C : ClosedRayWalk (RayGraph f) 5)
    (R : C.residueSum=0) : C.total≤30000 := by
  have S := R
  simp only [ClosedRayWalk.residueSum,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at S
  have W : (RayGraph f).residue (C.corner 0)+(RayGraph f).residue (C.corner 1)+
      (RayGraph f).residue (C.corner 2)+(RayGraph f).residue (C.corner 3)+
      (RayGraph f).residue (C.corner 4)=0 := by
    simp only [add_assoc]
    exact S
  let F : FiveCycle (RayGraph f) := ⟨C.corner,C.weight,C.arc,W⟩
  have H : F.total≤30000 := by
    fin_cases f
    · exact literal_degree_five0 F
    · exact literal_degree_five1 F
  simp only [ClosedRayWalk.total,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change C.weight 0+(C.weight 1+(C.weight 2+(C.weight 3+C.weight 4)))≤30000
  change C.weight 0+C.weight 1+C.weight 2+C.weight 3+C.weight 4≤30000 at H
  simpa only [add_assoc] using H

theorem uniform_walk_bound (f : Fin 2) (n : Nat) (C : ClosedRayWalk (RayGraph f) n) :
    C.total≤(n:Int)*6642 := by
  calc
    C.total≤ ∑ _ : Fin n,(6642:Int) := by
      exact Finset.sum_le_sum (fun i _=>rayGraph_cap f _ _ _ (C.arc i))
    _ = (n:Int)*6642 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem ordinary_ray_walk_bound (f : Fin 2) (n : Nat) (C : ClosedRayWalk (RayGraph f) n)
    (Dn : 3≤n) (R : C.residueSum=0) : C.total≤10000*((n:Int)-2) := by
  by_cases H : 6≤n
  · have U := uniform_walk_bound f n C
    omega
  · have K : n=3 ∨ n=4 ∨ n=5 := by omega
    rcases K with rfl|rfl|rfl
    · simpa using three_limit f C R
    · simpa using four_limit f C R
    · simpa using five_limit f C R

theorem exceptional_ray_walk_bound (f : Fin 2) (n : Nat) (C : ClosedRayWalk (RayGraph f) n) :
    C.total≤10000*(n:Int) := by
  have U := uniform_walk_bound f n C
  omega

end AK3.SSeven.Curvature
