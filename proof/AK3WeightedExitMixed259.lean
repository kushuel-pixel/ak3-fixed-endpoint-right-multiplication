import AK3WeightedExitAffine37Prefix
import AK3WeightedExitBrittonSpelling

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartExit (xY project degree degree_word degree_xy basisRun lastBlock ExcludesEndpoints
  project_basis_run project_block image_E3 image_D3 rowsGroup row1_mem basis_closure)
open AK3.RestartHistory (Move expPair)
open Verify.AtomicSemantics (evalState)
noncomputable section

private theorem r_fix : Fixes r base0 := startingS_fixed.2

private theorem prod_fix {a b : fQuot} (ha : Fixes a base0) (hb : Fixes b base0) :
    Fixes (a*b) base0 := by
  unfold Fixes at *
  rw [map_mul,run_mul,ha,hb]

theorem mixed_zero_before_last_xy (a b : Verify.F) (ns : List Move) (k : ℤ) :
    project (basisRun ns (lastBlock (mixedPrefix 0) a b))≠(1,xY k) := by
  rw [project_basis_run,project_block]
  apply separate_before_last_xy
  rw [mixed_prefix_project]
  have h : rShift 0=r := by simp [rShift]
  rw [h]
  exact ⟨⟨base0,prod_fix r_fix r_fix⟩,⟨base0,prod_fix r_fix (prod_fix r_fix r_fix)⟩⟩

theorem mixed_zero_or_not259_xy (j : ℤ) (h : j=0 ∨ ¬ (259:ℤ) ∣ j)
    (a b : Verify.F) (ns : List Move) (k : ℤ) :
    project (basisRun ns (lastBlock (mixedPrefix j) a b))≠(1,xY k) := by
  rcases h with rfl|h
  · exact mixed_zero_before_last_xy a b ns k
  · exact Affine37.mixed_prefix_7_or_37_xy j h a b ns k

theorem mixed_zero_or_not259_E3_D3 (j : ℤ) (h : j=0 ∨ ¬ (259:ℤ) ∣ j)
    (a b : Verify.F) (ns : List Move) :
    ExcludesEndpoints (project (basisRun ns (lastBlock (mixedPrefix j) a b))) := by
  unfold ExcludesEndpoints
  rw [image_E3,image_D3]
  exact ⟨mixed_zero_or_not259_xy j h a b ns 1,
    mixed_zero_or_not259_xy j h a b ns (-3)⟩

private theorem degree_r : degree r=Multiplicative.ofAdd 1 := by
  change degree (fPi (evalState AK3.Class31Route.S).2)=_
  apply Multiplicative.toAdd.injective
  rw [degree_word]
  decide +kernel

private theorem degree_conj (d w : fQuot) : degree (d*w*d⁻¹)=degree w := by
  rw [map_mul,map_mul,map_inv,mul_comm (degree d) (degree w),mul_assoc,mul_inv_cancel,mul_one]

/-- Future all-j integration consumes just the stated length-invariance
interface. It is not an unconditional theorem about multiples of 259. -/
theorem mixed_all_of_cyclic_length
    (conjLen : ∀ s t : List BrittonSpelling.Segment,
      BrittonSpelling.cyclicOK s=true → BrittonSpelling.cyclicOK t=true →
      (∃ c : fQuot, BrittonSpelling.eval s=c*BrittonSpelling.eval t*c⁻¹) →
      s.length=t.length)
    (j : ℤ) (a b : Verify.F) (ns : List Move) (k : ℤ) :
    project (basisRun ns (lastBlock (mixedPrefix j) a b))≠(1,xY k) := by
  rw [project_basis_run,project_block]
  intro hit
  let p := project (mixedPrefix j)
  let q := lastBlock p (fPi a) (fPi b)
  have mem := row1_mem q
  rw [←basis_closure ns q,hit] at mem
  have sub : rowsGroup ((1:fQuot),xY k) ≤ Subgroup.closure {xY k} := by
    apply (Subgroup.closure_le _).2
    intro t ht
    rcases (show t=1 ∨ t=xY k by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht) with e|e
    · rw [e]; exact (Subgroup.closure ({xY k}:Set fQuot)).one_mem
    · rw [e]; exact Subgroup.mem_closure_singleton_self (xY k)
  obtain ⟨e,he⟩ := Subgroup.mem_closure_singleton.mp (sub mem)
  have shape : p.1=(fPi a)⁻¹*(xY k)^e*((fPi a)⁻¹)⁻¹ := by
    change (xY k)^e=fPi a*p.1*(fPi a)⁻¹ at he
    rw [he]
    group
  have hx : (degree p.1).toAdd=2 := by
    dsimp only [p]
    rw [mixed_prefix_project]
    change (degree (r*rShift j)).toAdd=2
    rw [degree.map_mul,show (degree (rShift j))=degree r from degree_conj _ _,degree_r]
    decide +kernel
  have n : (degree ((xY k)^e)).toAdd=e := by
    rw [map_zpow,degree_xy]
    change e • (1:ℤ)=e
    simp only [zsmul_one,Int.cast_id]
  rw [shape,degree_conj,n] at hx
  rw [hx] at shape
  exact BrittonSpelling.no_squared_conjugate_of_length conjLen j k _ shape

end
open Lean in
run_cmd do
  for d in [``mixed_zero_before_last_xy,``mixed_zero_or_not259_xy,
      ``mixed_zero_or_not259_E3_D3,``mixed_all_of_cyclic_length] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit
