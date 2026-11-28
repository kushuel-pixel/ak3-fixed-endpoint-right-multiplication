import AK3SSevenQf

namespace AK3.SSeven.Curvature

/-- Pure integer last step. The Euler and incidence-derived inequalities
are explicit hypotheses, not a construction of a relative diagram. -/
theorem no_spherical_weights (D M V E F : ℤ) (pos : 0<D)
    (Euler : V-E+F=2) (faces : 2*D*F<M) (vertices : M≤2*D*(E-V+1)) : False := by
  have rewrite : E-V+1=F-1 := by omega
  rw [rewrite] at vertices
  rw [mul_sub,mul_one] at vertices
  omega

theorem at_least_six_bound (degree : ℤ) (H : 6≤degree) :
    6642*degree≤10000*(degree-2) := by omega

theorem exceptional_bound (degree : ℤ) (H : 0≤degree) :
    6642*degree≤10000*degree := by omega

theorem face_sums_checked :
    ([20036,20025,20042,20029,20030,20024,20044] : List ℤ).all
      (fun n=>decide (20000<n))=true := by decide +kernel

/-- The surfaced finite small-degree bounds satisfy the needed
curvature inequalities. This does not compute the tabulated maxima. -/
theorem reported_small_bounds_admissible :
    ((([9915,9922,19886,19886,29870,29875] : List ℤ).zip
       [10000,10000,20000,20000,30000,30000]).all
       (fun p=>decide (p.1≤p.2)))=true := by decide +kernel

open Lean in
run_cmd do
  for n in [``no_spherical_weights,``at_least_six_bound,``exceptional_bound,
      ``face_sums_checked,``reported_small_bounds_admissible] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
