import AK3WeightedExitAffine37
import AK3WeightedExitDihedralPrefix

namespace AK3.WeightedExit.Affine37
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartExit (xY project degree degree_word basisRun lastBlock ExcludesEndpoints
  project_basis_run project_block image_E3 image_D3)
open AK3.RestartHistory (Move expPair)
open Verify.AtomicSemantics (evalState)
open MulOpposite
noncomputable section

theorem image_r : image r=op (affine 29) := by
  rw [r_word,map_mul,map_mul,map_mul,map_mul,map_inv,image_x,image_y_pow,image_y_pow]
  apply unop_injective
  decide +kernel

theorem image_shift_r (j : ℤ) : image (rShift j)=op (affine (29+25*(j:P37))) := by
  unfold rShift
  rw [map_mul,map_mul,map_inv,image_r,image_y_pow]
  apply unop_injective
  ext z
  change 26*(z+(j:P37))+29-(j:P37) = 26*z+(29+25*(j:P37))
  ring

theorem image_mixed_right (j : ℤ) :
    image (project (mixedPrefix j)).2=op (translation (16*(j:P37))) := by
  rw [mixed_prefix_project]
  change image (rShift j*(r*rShift j))=_
  rw [map_mul,map_mul,image_shift_r,image_r]
  apply unop_injective
  ext z
  change 26*(26*(26*z+(29+25*(j:P37)))+29)+(29+25*(j:P37))=z+16*(j:P37)
  calc
    _ = (26*26*26)*z+(26*26+26+1)*29+((26*26+1)*25)*(j:P37) := by ring
    _ = _ := by rw [show (26*26*26:P37)=1 by decide +kernel,
        show (26*26+26+1:P37)=0 by decide +kernel, show ((26*26+1)*25:P37)=16 by decide +kernel,
        one_mul,zero_mul,add_zero]

private theorem degree_r : degree r=Multiplicative.ofAdd 1 := by
  change degree (fPi (evalState AK3.Class31Route.S).2)=_
  apply Multiplicative.toAdd.injective
  rw [degree_word]
  decide +kernel

private theorem degree_shift_r (j : ℤ) : degree (rShift j)=degree r := by
  unfold rShift
  rw [map_mul,map_mul,map_inv,mul_comm (degree (fy^j)) (degree r),mul_assoc,mul_inv_cancel,mul_one]

theorem mixed_right_multiple (j : ℤ) (hj : (j:P37)≠0) :
    MultipleNontrivialImage (project (mixedPrefix j)).2 := by
  constructor
  · rw [mixed_prefix_project]
    change (degree (rShift j*(r*rShift j))).toAdd%3=0
    simp only [degree.map_mul,degree_shift_r,degree_r]
    decide +kernel
  · rw [image_mixed_right]
    intro h
    have h0 := congrArg (fun a : Act37 => unop a (0:P37)) h
    change 0+16*(j:P37)=0 at h0
    rw [zero_add] at h0
    have cancel : ∀ t : P37, 16*t=0 → t=0 := by decide +kernel
    exact hj (cancel _ h0)

theorem mixed_prefix_before_last_xy (j : ℤ) (hj : (j:P37)≠0)
    (a b : Verify.F) (ns : List Move) (k : ℤ) :
    project (basisRun ns (lastBlock (mixedPrefix j) a b))≠(1,xY k) := by
  rw [project_basis_run,project_block]
  exact multiple_before_last_xy _ (Or.inr (mixed_right_multiple j hj)) (fPi a) (fPi b) ns k

/-- Mod 7 detects the even first row; mod 37 detects the second row of
height three. Only simultaneous divisibility escapes these two tests. -/
theorem mixed_prefix_7_or_37_xy (j : ℤ) (hj : ¬ (259:ℤ) ∣ j)
    (a b : Verify.F) (ns : List Move) (k : ℤ) :
    project (basisRun ns (lastBlock (mixedPrefix j) a b))≠(1,xY k) := by
  by_cases h7 : (j:ZMod 7)=0
  · apply mixed_prefix_before_last_xy
    intro h37
    have d7 : (7:ℤ) ∣ j := (ZMod.intCast_zmod_eq_zero_iff_dvd j 7).mp h7
    have d37 : (37:ℤ) ∣ j := (ZMod.intCast_zmod_eq_zero_iff_dvd j 37).mp h37
    exact hj (by omega)
  · exact AK3.WeightedExit.Dihedral.mixed_prefix_before_last_xy j h7 a b ns k

theorem mixed_prefix_7_or_37_E3_D3 (j : ℤ) (hj : ¬ (259:ℤ) ∣ j)
    (a b : Verify.F) (ns : List Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (mixedPrefix j) a b))) := by
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨mixed_prefix_7_or_37_xy j hj a b ns 1,
    mixed_prefix_7_or_37_xy j hj a b ns (-3)⟩

theorem mixed_j7_mod37_control (a b : Verify.F) (ns : List Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (mixedPrefix 7) a b))) :=
  mixed_prefix_7_or_37_E3_D3 7 (by decide +kernel) a b ns

end
open Lean in
run_cmd do
  for d in [``image_r,``image_shift_r,``image_mixed_right,``mixed_right_multiple,
      ``mixed_prefix_before_last_xy,``mixed_prefix_7_or_37_xy,``mixed_prefix_7_or_37_E3_D3,
      ``mixed_j7_mod37_control] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.Affine37
