import AK3TerminalCriterion
import AK3LeadingNRaw

namespace AK3.Terminal
open AK3.Class31Orbit (fQuot fx fy)
open AK3.LeadingN (height)
open AK3.RestartExit (xY degree)
noncomputable section

theorem exit_conjugate_x (k : ℤ) :
    xY k=fy^(3*k)*fx*(fy^(3*k))⁻¹ := by
  have e : fx⁻¹*fy^(3*k)*fx=fy^(4*k) := AK3.RestartFreeY.pinch k
  have e' : fy^(3*k)*fx=fx*fy^(4*k) := by
    calc
      _ = fx*(fx⁻¹*fy^(3*k)*fx) := by group
      _ = _ := by rw [e]
  change fx*fy^k=fy^(3*k)*fx*(fy^(3*k))⁻¹
  rw [e',mul_assoc,←zpow_neg,←zpow_add]
  congr 2
  omega

theorem rowGood_conj_invariant {G : Type*} [Group G] (χ : G →* Multiplicative ℤ) (z w a : G) :
    RowGood χ (a*z*a⁻¹) w ↔ RowGood χ z w := by
  have e : ∀ n : ℤ, (a*z*a⁻¹)^n=a*z^n*a⁻¹ := fun n =>
    (map_zpow (MulAut.conj a).toMonoidHom z n).symm
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c*a,?_⟩
    conv_lhs => rw [hc]
    rw [e]
    group
  · rintro ⟨c,hc⟩
    refine ⟨c*a⁻¹,?_⟩
    rw [e]
    conv_lhs => rw [hc]
    group

theorem criterion_xy (p : fQuot×fQuot) (k : ℤ) :
    CanEnd p (xY k) ↔ CoprimeRows degree p ∧ RowGood degree fx p.1 ∧ RowGood degree fx p.2 := by
  rw [exact_criterion degree p _ (AK3.RawCN.xy_height k)]
  have one (w : fQuot) : RowGood degree (xY k) w ↔ RowGood degree fx w := by
    rw [exit_conjugate_x]
    exact rowGood_conj_invariant degree fx w _
  rw [one,one]

theorem zero_rowGood (w : fQuot) (h : height degree w=0) :
    RowGood degree fx w ↔ w=1 := by
  unfold RowGood
  rw [h,zpow_zero]
  simp

end
open Lean in
run_cmd do
  for d in [``exit_conjugate_x,``rowGood_conj_invariant,``criterion_xy,``zero_rowGood] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal
