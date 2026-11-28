import AK3SSevenEuler

namespace AK3.SSeven.Curvature

/-- An oriented interval carries the masses of its traversed boundary
edge occurrences and the assigned integer at its left end. -/
structure Segment where
  masses : List ℤ
  left : ℤ

def Segment.mass (s : Segment) : ℤ := s.masses.sum
def Segment.right (s : Segment) : ℤ := s.mass-s.left

theorem Segment.endpoint_sum (s : Segment) : s.left+s.right=s.mass := by
  simp [Segment.right]

theorem face_endpoints (segments : List Segment) :
    (segments.map (fun s=>s.left+s.right)).sum = (segments.flatMap Segment.masses).sum := by
  induction segments with
  | nil => rfl
  | cons s tail ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append,s.endpoint_sum,ih,Segment.mass]

theorem exact_face_mass (row : List ℤ) (start : Nat) (segments : List Segment)
    (cover : segments.flatMap Segment.masses=row.rotate start) :
    (segments.map (fun s=>s.left+s.right)).sum=row.sum := by
  rw [face_endpoints,cover]
  exact (List.rotate_perm row start).sum_eq

/-- Consecutive intervals give a cover if their positive lengths add
to the circumference. This describes the incidence mass without
counting any vertex only once: occurrences carry the weights. -/
def splitAtLengths (row : List ℤ) : List Nat→List (List ℤ)
  | [] => []
  | k::ks => row.take k :: splitAtLengths (row.drop k) ks

theorem split_cover (row : List ℤ) (widths : List Nat) (H : widths.sum=row.length) :
    (splitAtLengths row widths).flatten=row := by
  induction widths generalizing row with
  | nil =>
    have e : row.length=0 := H.symm
    simp [List.length_eq_zero_iff.mp e,splitAtLengths]
  | cons k ks ih =>
    have h : ks.sum=(row.drop k).length := by
      rw [List.length_drop]
      simp only [List.sum_cons] at H
      omega
    simp only [splitAtLengths,List.flatten_cons,ih _ h,List.take_append_drop]

theorem short_face_mass (row : List ℤ) (start : Nat)
    (segments : List Segment) (widths : List Nat) (L : widths.sum=row.length)
    (H : segments.map Segment.masses = splitAtLengths (row.rotate start) widths) :
    (segments.map (fun s=>s.left+s.right)).sum=row.sum := by
  apply exact_face_mass row start segments
  change (segments.map Segment.masses).flatten=row.rotate start
  rw [H]
  exact split_cover (row.rotate start) widths (by simpa using L)

theorem list_ray_mass {ray : ℤ} (weights : List ℤ)
    (H : ∀ w∈weights, w≤ray) : weights.sum≤(weights.length:ℤ)*ray := by
  induction weights with
  | nil => simp
  | cons w l ih =>
    have Hw : w≤ray := H w (List.mem_cons_self)
    have Hl : l.sum≤(l.length:ℤ)*ray := ih (fun d h=>H d (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    omega

theorem ordinary_long_vertex (weights : List ℤ) (degree : 6≤weights.length)
    (H : ∀ w∈weights, w≤6642) : weights.sum≤(weights.length-2:ℤ)*10000 := by
  have L := list_ray_mass weights H
  have D : (6:ℤ)≤(weights.length:ℤ) := by exact_mod_cast degree
  have E := at_least_six_bound _ D
  calc
    weights.sum≤(weights.length:ℤ)*6642 := L
    _ = 6642*(weights.length:ℤ) := mul_comm _ _
    _ ≤ 10000*((weights.length:ℤ)-2) := E
    _ = ((weights.length:ℤ)-2)*10000 := mul_comm _ _

theorem exceptional_vertex (weights : List ℤ) (H : ∀ w∈weights, w≤6642) :
    weights.sum≤(weights.length:ℤ)*10000 := by
  apply list_ray_mass
  intro w Hw
  exact (H w Hw).trans (by decide)

open Lean in
run_cmd do
  for n in [``Segment.endpoint_sum,``face_endpoints,``exact_face_mass,``split_cover,``short_face_mass,
    ``list_ray_mass,``ordinary_long_vertex,``exceptional_vertex] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
