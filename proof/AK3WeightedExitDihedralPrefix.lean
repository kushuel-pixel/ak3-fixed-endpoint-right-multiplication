import AK3WeightedExitDihedral

namespace AK3.WeightedExit.Dihedral
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartExit (xY project degree degree_word basisRun lastBlock ExcludesEndpoints
  project_basis_run project_block image_E3 image_D3)
open AK3.RestartHistory (Move expPair)
open Verify.AtomicSemantics (evalState)
open MulOpposite
noncomputable section

theorem image_r : image r=op (rflc 3) := by
  rw [r_word,map_mul,map_mul,map_mul,map_mul,map_inv,image_x,image_y_pow,image_y_pow]
  apply unop_injective
  decide +kernel

theorem image_shift_r (j : ℤ) : image (rShift j)=op (rflc (3-2*(j:P7))) := by
  unfold rShift
  rw [map_mul,map_mul,map_inv,image_r,image_y_pow]
  apply unop_injective
  ext s
  change -(s+(j:P7))+3-(j:P7) = -s+(3-2*(j:P7))
  rw [two_mul]
  abel

theorem image_mixed_left (j : ℤ) :
    image (project (mixedPrefix j)).1 = op (addC (-(2*(j:P7)))) := by
  rw [mixed_prefix_project]
  change image (r*rShift j)=_
  rw [map_mul,image_r,image_shift_r]
  apply unop_injective
  ext s
  change -(-s+3)+(3-2*(j:P7)) = s+(-(2*(j:P7)))
  abel

private theorem degree_r : degree r=Multiplicative.ofAdd 1 := by
  change degree (fPi (evalState AK3.Class31Route.S).2)=_
  apply Multiplicative.toAdd.injective
  rw [degree_word]
  decide +kernel

private theorem degree_shift_r (j : ℤ) : degree (rShift j)=degree r := by
  unfold rShift
  rw [map_mul,map_mul,map_inv,mul_comm (degree (fy^j)) (degree r),mul_assoc,mul_inv_cancel,mul_one]

theorem mixed_left_even (j : ℤ) (hj : (j:P7)≠0) :
    EvenNontrivialImage (project (mixedPrefix j)).1 := by
  constructor
  · rw [mixed_prefix_project]
    change (degree (r*rShift j)).toAdd % 2=0
    rw [map_mul,degree_shift_r,degree_r]
    decide +kernel
  · rw [image_mixed_left]
    intro h
    have h0 := congrArg (fun a : Act7 => unop a (0:P7)) h
    change 0+(-(2*(j:P7)))=0 at h0
    rw [zero_add,neg_eq_zero] at h0
    have cancel : ∀ t : P7, 2*t=0 → t=0 := by decide +kernel
    exact hj (cancel _ h0)

/-- An independent finite quotient handles this exact mixed prefix. No
weighted lifted fixed-point premise, and no restriction on the final block. -/
theorem mixed_prefix_before_last_xy (j : ℤ) (hj : (j:P7)≠0)
    (a b : Verify.F) (ns : List Move) (k : ℤ) :
    project (basisRun ns (lastBlock (mixedPrefix j) a b))≠(1,xY k) := by
  rw [project_basis_run,project_block]
  exact even_before_last_xy _ (Or.inl (mixed_left_even j hj)) (fPi a) (fPi b) ns k

theorem mixed_prefix_before_last_E3_D3 (j : ℤ) (hj : (j:P7)≠0)
    (a b : Verify.F) (ns : List Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (mixedPrefix j) a b))) := by
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨mixed_prefix_before_last_xy j hj a b ns 1,
    mixed_prefix_before_last_xy j hj a b ns (-3)⟩

theorem mixed_unit_alternate_control (a b : Verify.F) (ns : List Move) :
    (¬ (LiveFix (project (mixedPrefix 1)).1 ∨ LiveFix (project (mixedPrefix 1)).2)) ∧
    ExcludesEndpoints (project (basisRun ns (lastBlock (mixedPrefix 1) a b))) :=
  ⟨mixed_unit_not_terminal_fix_premise,mixed_prefix_before_last_E3_D3 1 (by decide +kernel) a b ns⟩

end
open Lean in
run_cmd do
  for d in [``image_r,``image_shift_r,``image_mixed_left,``mixed_left_even,
      ``mixed_prefix_before_last_xy,``mixed_prefix_before_last_E3_D3,``mixed_unit_alternate_control] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.Dihedral
