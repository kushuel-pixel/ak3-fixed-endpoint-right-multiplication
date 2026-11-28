import AK3RestartRefinedGeometry
import AK3RestartRefinedHistory

namespace AK3.RestartRefined
open AK3.Class31Orbit (fQuot)
open AK3.RestartCoset AK3.RestartScalar AK3.RestartHistory
open AK3.RestartBands (baseL)
noncomputable section

def orientation (a : ℤ) : ℤ := if 0 ≤ a then 1 else -1

private theorem orientation_bounds (a : ℤ) : -1 ≤ orientation a ∧ orientation a ≤ 1 := by
  unfold orientation
  split <;> decide

private theorem orient_mul (a : ℤ) : a*orientation a = (a.natAbs:ℤ) := by
  unfold orientation
  split
  · rw [mul_one,Int.natAbs_of_nonneg ‹0 ≤ a›]
  · rw [mul_neg_one,Int.ofNat_natAbs_of_nonpos (by omega)]

def bound (a s : ℤ) : ℕ := 2*a.natAbs + (a-s).natAbs + (s-2*a).natAbs

def witness (J : Subgroup fQuot) (a s : ℤ) (c : Cos J) : ℤ := by
  classical
  exact if c=A6 J then orientation (a-s) else
    if c=base J then orientation (s-2*a) else
      if c=A5 J ∨ c=EZero J then orientation a else 0

theorem witness_bounds (J : Subgroup fQuot) (a s : ℤ) (c : Cos J) :
    -1 ≤ witness J a s c ∧ witness J a s c ≤ 1 := by
  unfold witness
  split
  · exact orientation_bounds _
  · split
    · exact orientation_bounds _
    · split
      · exact orientation_bounds _
      · decide

theorem witness_score (J : Subgroup fQuot) (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (z : Verify.F) (a s : ℤ) (e : expPair z = (a,s)) :
    score J (witness J a s) z = (bound a s : ℤ) := by
  obtain ⟨h6,h5,h56,hE,hE6⟩ := separated J hL hp
  have at6 : witness J a s (A6 J) = orientation (a-s) := by simp [witness]
  have at3 : witness J a s (base J) = orientation (s-2*a) := by simp [witness,h6.symm]
  have at5 : witness J a s (A5 J) = orientation a := by simp [witness,h56,h5]
  have atE : witness J a s (EZero J) = orientation a := by simp [witness,hE6,hE]
  unfold score
  rw [e,p_weight,q_weight J hL,at6,at3,at5,atE]
  change (a-s)*(orientation (a-s)-orientation (s-2*a)) +
      a*(orientation a+orientation a-orientation (s-2*a)) = _
  calc
    _ = (a-s)*orientation (a-s) + (s-2*a)*orientation (s-2*a) + 2*(a*orientation a) := by ring
    _ = _ := by
      rw [orient_mul,orient_mul,orient_mul,bound]
      push_cast
      ring

end
open Lean in
run_cmd do
  for d in [``witness_bounds,``witness_score] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartRefined
