import AK3RestartNormalization
import AK3RestartSignedTrace
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace AK3.RestartHistory
open AK3.Class31Orbit (fQuot fPi)
open AK3.Class31Height (exponent exponent_mul exponent_inv)
open AK3.RestartCoset AK3.RestartBands
noncomputable section

def seedSpan (J : Subgroup fQuot) (z : Chains J) : Prop :=
  ∃ a b c : ℤ, z=a • Cbase J U + b • Cbase J V0 + c • Cbase J W

theorem span_add (J : Subgroup fQuot) {z w : Chains J}
    (hz : seedSpan J z) (hw : seedSpan J w) : seedSpan J (z+w) := by
  obtain ⟨a,b,c,rfl⟩ := hz
  obtain ⟨u,v,t,rfl⟩ := hw
  refine ⟨a+u,b+v,c+t,?_⟩
  simp only [add_smul]
  abel

theorem span_smul (J : Subgroup fQuot) (m : ℤ) {z : Chains J}
    (hz : seedSpan J z) : seedSpan J (m • z) := by
  obtain ⟨a,b,c,rfl⟩ := hz
  exact ⟨m*a,m*b,m*c,by rw [smul_add,smul_add,mul_smul,mul_smul,mul_smul]⟩

theorem span_neg (J : Subgroup fQuot) {z : Chains J}
    (h : seedSpan J z) : seedSpan J (-z) := by simpa only [neg_one_zsmul] using span_smul J (-1) h

def spanSub (J : Subgroup fQuot) : Subgroup fQuot where
  carrier := {a | a∈J ∧ seedSpan J (Cbase J a)}
  one_mem' := by
    change (1:fQuot)∈J ∧ seedSpan J (Cbase J 1)
    refine ⟨J.one_mem,0,0,0,?_⟩
    rw [show Cbase J 1 = 0 from chainAt_one J _,zero_smul,zero_smul,zero_smul,add_zero,add_zero]
  mul_mem' := by
    intro a b ha hb
    change a∈J ∧ seedSpan J (Cbase J a) at ha
    change b∈J ∧ seedSpan J (Cbase J b) at hb
    change a*b∈J ∧ seedSpan J (Cbase J (a*b))
    refine ⟨J.mul_mem ha.1 hb.1,?_⟩
    rw [Cbase_mul_fix J _ _ ha.1]
    exact span_add J ha.2 hb.2
  inv_mem' := by
    intro a ha
    change a∈J ∧ seedSpan J (Cbase J a) at ha
    change a⁻¹∈J ∧ seedSpan J (Cbase J a⁻¹)
    refine ⟨J.inv_mem ha.1,?_⟩
    rw [Cbase_inv_fix J _ ha.1]
    exact span_neg J ha.2

theorem base_restricts_to_span (J : Subgroup fQuot) (hL : baseL≤J) (g : fQuot)
    (hg : g∈baseL) : seedSpan J (Cbase J g) := by
  have hh : baseL ≤ spanSub J := by
    refine (Subgroup.closure_le (spanSub J)).2 ?_
    intro a ha
    have mj : a∈J := hL (Subgroup.subset_closure ha)
    change a∈J ∧ seedSpan J (Cbase J a)
    rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ha :
      a=U ∨ a=V0 ∨ a=W) with rfl | rfl | rfl
    · exact ⟨mj,1,0,0,by simp⟩
    · exact ⟨mj,0,1,0,by simp⟩
    · exact ⟨mj,0,0,1,by simp⟩
  exact (show g∈J ∧ seedSpan J (Cbase J g) from hh hg).2

end
open Lean in
run_cmd do
  for n in [``span_add,``span_smul,``base_restricts_to_span] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartHistory
