import AK3SSevenCommonAction

namespace AK3.SSeven
open Verify.AtomicSemantics FreeGroup MulOpposite

variable {G : Type} [Group G] (y u : G)
variable (Y : y^5=1) (U : u^5=1) (R : ∀ i, evaluate y u (relator i)=1)

include Y U R in
theorem original_common_nonconjugate (H : y≠1) :
    ∀ c : Common, c*commonMap (mk aWord)*c⁻¹≠commonMap (mk fWord) := by
  intro c C
  obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective RBNorm c
  have E : commonMap (d*mk aWord*d⁻¹)=commonMap (mk fWord) := by
    rw [commonMap.map_mul,commonMap.map_mul,commonMap.map_inv]
    exact C
  have e := congrArg (commonAction y u Y U R) E
  change action y u (d*mk aWord*d⁻¹)=action y u (mk fWord) at e
  have eq : applyAction y u (d*mk aWord*d⁻¹) (0,1)=(0,1) := by
    change unop (action y u (d*mk aWord*d⁻¹)) (0,1)=(0,1)
    rw [e]
    exact f_fixed_zero y u Y U
  have h := fix_from_conj y u eq
  rw [actual_a] at h
  exact A_no_fix y u Y U R H _ (fix_from_conj y u h)

open Lean in
run_cmd do
  for n in [``original_common_nonconjugate] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
