import AK3RestartScalarAction

namespace AK3.RestartRefined
open AK3.Class31Orbit (fQuot fPi)
open AK3.RestartCoset AK3.RestartScalar Verify.ReducedWords Verify.AtomicSemantics
noncomputable section

def xCount : Word → ℕ
  | [] => 0
  | letter::tail => (if letter.1=0 then 1 else 0) + xCount tail

theorem spelled_count_le (J : Subgroup fQuot) (w : Cos J → ℤ)
    (hw : ∀ c, -1 ≤ w c ∧ w c ≤ 1) (v : Word) (c : Cos J) :
    count J w (FreeGroup.mk v) c ≤ (xCount v : ℤ) := by
  induction v generalizing c with
  | nil =>
    change count J w 1 c ≤ 0
    rw [count_one]
  | cons letter tail ih =>
    obtain ⟨i,b⟩ := letter
    have e : FreeGroup.mk ((i,b)::tail) = FreeGroup.mk [(i,b)] * FreeGroup.mk tail :=
      by rw [FreeGroup.mul_mk]; rfl
    rw [e,count_mul]
    have ht := ih (rightMove J (fPi (FreeGroup.mk [(i,b)])) c)
    fin_cases i
    · cases b
      · change count J w Verify.x⁻¹ c + _ ≤ (1+xCount tail : ℕ)
        rw [count_X]
        have lo := (hw (rightMove J (AK3.Class31Orbit.fx)⁻¹ c)).1
        omega
      · change count J w Verify.x c + _ ≤ (1+xCount tail : ℕ)
        rw [count_x]
        have hi := (hw c).2
        omega
    · cases b
      · change count J w Verify.y⁻¹ c + _ ≤ (0+xCount tail : ℕ)
        rw [count_inv,count_y,neg_zero,zero_add]
        simpa only [Nat.zero_add] using ht
      · change count J w Verify.y c + _ ≤ (0+xCount tail : ℕ)
        rw [count_y,zero_add]
        simpa only [Nat.zero_add] using ht

theorem spelled_power_count_le (J : Subgroup fQuot) (w : Cos J → ℤ)
    (hw : ∀ c, -1 ≤ w c ∧ w c ≤ 1) (v : Word) (m : ℕ) (c : Cos J) :
    count J w ((FreeGroup.mk v)^m) c ≤ (m:ℤ) * (xCount v : ℤ) := by
  induction m with
  | zero => rw [pow_zero,count_one,Int.natCast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,count_mul,Int.natCast_succ,add_mul,one_mul]
    apply add_le_add ih
    exact spelled_count_le J w hw v _

end
open Lean in
run_cmd do
  for d in [``spelled_count_le,``spelled_power_count_le] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartRefined
