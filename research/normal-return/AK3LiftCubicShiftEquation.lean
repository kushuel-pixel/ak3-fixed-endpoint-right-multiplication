import AK3LiftCubicTrial
import Mathlib.Tactic.LinearCombination

/-! A scalar test for any product of y-translates of the first discrepancy. -/
namespace AK3.Lift.CubicShiftEquation

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.CubicConjugators AK3.Lift.CubicTrial
open Multiplicative
open AK3.Lift.RowBlocks AK3.Lift.CubicTarget
open scoped commutatorElement

variable {R G : Type*} [CommRing R] [Group G]

/-- Read a signed list as a Laurent polynomial evaluated at the unit b. -/
def evaluate (b : Rˣ) : List (ℤ × ℤ) → R
  | [] => 0
  | (k,n) :: rest => (n : R) * ((b^k : Rˣ) : R) + evaluate b rest

/-- Conjugation by y and by the endpoint e scales the additive translations. -/
structure TranslationAction (R G : Type*) [CommRing R] [Group G] where
  rep : F →* G
  translation : Multiplicative R →* G
  injective : Function.Injective translation
  beta : Rˣ
  alpha : R
  delta : Rˣ
  readsD : rep discrepancy = translation (ofAdd (delta : R))
  scalesY (u : R) : rep Y * translation (ofAdd u) * (rep Y)⁻¹ = translation (ofAdd ((beta : R)*u))
  scalesE (u : R) : rep e * translation (ofAdd u) * (rep e)⁻¹ = translation (ofAdd (alpha*u))

variable (A : TranslationAction R G)

private theorem scales_inverse (u : R) :
    (A.rep Y)⁻¹ * A.translation (ofAdd u) * A.rep Y = A.translation (ofAdd ((↑A.beta⁻¹ : R)*u)) := by
  have h := A.scalesY ((↑A.beta⁻¹ : R)*u)
  rw [← mul_assoc,Units.mul_inv,one_mul] at h
  rw [← h]
  group

private theorem scales_power (k : ℤ) (u : R) :
    (A.rep Y)^k * A.translation (ofAdd u) * ((A.rep Y)^k)⁻¹ =
      A.translation (ofAdd (((A.beta^k : Rˣ) : R)*u)) := by
  induction k using Int.induction_on generalizing u with
  | zero => simp
  | succ i ih =>
    rw [zpow_add,zpow_add,zpow_one,zpow_one,Units.val_mul]
    calc
      _ = (A.rep Y)^(i : ℤ) * (A.rep Y * A.translation (ofAdd u) * (A.rep Y)⁻¹) *
          ((A.rep Y)^(i : ℤ))⁻¹ := by group
      _ = _ := by rw [A.scalesY,ih,mul_assoc]
  | pred i ih =>
    rw [zpow_sub,zpow_sub,zpow_one,zpow_one,Units.val_mul]
    calc
      _ = (A.rep Y)^(-(i : ℤ)) * ((A.rep Y)⁻¹ * A.translation (ofAdd u) * A.rep Y) *
          ((A.rep Y)^(-(i : ℤ)))⁻¹ := by group
      _ = _ := by rw [scales_inverse,ih,mul_assoc]

private theorem read_product (xs : List (ℤ × ℤ)) :
    A.rep (shiftProduct xs) = A.translation (ofAdd (evaluate A.beta xs * (A.delta : R))) := by
  induction xs with
  | nil => simp [shiftProduct,evaluate]
  | cons p xs ih =>
    rcases p with ⟨k,n⟩
    have shift : A.rep (translateD k) = A.translation (ofAdd (((A.beta^k : Rˣ) : R)*(A.delta : R))) := by
      simpa only [translateD,map_mul,map_inv,map_zpow,A.readsD] using scales_power A k (A.delta : R)
    simp only [shiftProduct,map_mul,map_zpow,shift,ih,evaluate,add_mul,ofAdd_add]
    rw [← map_zpow,← ofAdd_zsmul,zsmul_eq_mul,← mul_assoc]

/-- The same scalar equation decides conjugacy for all lists, including negative
indices and multiplicities. A genuine representation of Q makes this a necessary test in Q. -/
theorem conjugates_iff (xs : List (ℤ × ℤ)) :
    A.rep ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) = A.rep e ↔
      (A.alpha-1) * evaluate A.beta xs = 1 := by
  let h := shiftProduct xs
  have word : (h*trialWord)*r*(h*trialWord)⁻¹ = h*discrepancy*e*h⁻¹ := by unfold discrepancy; group
  change A.rep ((h*trialWord)*r*(h*trialWord)⁻¹) = A.rep e ↔ _
  rw [word,map_mul,map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
  have move {a b c : G} : a*c = c*b ↔ a = c*b*c⁻¹ := by
    exact eq_mul_inv_iff_mul_eq.symm
  dsimp only [h]
  rw [move,read_product A xs,A.readsD,A.scalesE,← map_mul,← ofAdd_add]
  constructor
  · intro eq
    have he := congrArg toAdd (A.injective eq)
    change evaluate A.beta xs * (A.delta : R) + (A.delta : R) =
      A.alpha * (evaluate A.beta xs * (A.delta : R)) at he
    apply A.delta.isUnit.mul_left_inj.mp
    linear_combination -he
  · intro eq
    apply congrArg (fun u : R => A.translation (ofAdd u))
    linear_combination -(A.delta : R)*eq

/-- Killing the middle and cube makes the scalar equation necessary for the
same conjugator after every allowed insertion in the remaining cubic class. -/
theorem necessary_after_insertions (middle_eq : A.rep middle = 1) (cube_eq : A.rep cube = 1)
    {c : F} (same : rowProjection cube c = rowProjection cube v) (xs : List (ℤ × ℤ))
    (hit : rowProjection (powerCandidate 6*c) ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) =
      rowProjection (powerCandidate 6*c) e) : (A.alpha-1)*evaluate A.beta xs = 1 := by
  let factor : Q →* G := QuotientGroup.lift _ A.rep (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset middle_eq (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · change A.rep ⁅cube,X⁆ = 1
      simp [map_commutatorElement,cube_eq]
    · change A.rep ⁅cube,Y⁆ = 1
      simp [map_commutatorElement,cube_eq]))
  exact (conjugates_iff A xs).mp (congrArg factor (witness_in_quotient same hit))

open Lean in
run_cmd do
  for n in [``conjugates_iff, ``necessary_after_insertions] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicShiftEquation
