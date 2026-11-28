import AK3RestartYFreeFinal

namespace AK3.RestartPorts
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartBands (baseL)
open AK3.RestartCoset AK3.RestartFreeY MulOpposite
noncomputable section

variable (J : Subgroup fQuot)

def rightPermHom : fQuot →* (Equiv.Perm (Cos J))ᵐᵒᵖ where
  toFun g := op (rightPerm J g)
  map_one' := congrArg op (Equiv.ext (rightMove_one J))
  map_mul' g h := congrArg op (rightPerm_mul J g h)

theorem rightPerm_zpow (g : fQuot) (n : ℤ) :
    rightPerm J (g^n) = (rightPerm J g)^n := by
  have h := congrArg unop (map_zpow (rightPermHom J) g n)
  change unop (op (rightPerm J (g^n))) = unop ((op (rightPerm J g))^n) at h
  simpa only [unop_zpow,unop_op] using h

theorem edge_iff_source (c d : Cos J) :
    edgeOf J c = edgeOf J d ↔ ∃ k : ℤ, rightMove J (fy^(3*k)) c = d := by
  rw [edge_same_iteration,yThree_is_right_y_pow_three]
  change (∃ n : ℤ, ((rightPerm J (fy^(3:ℤ)))^n) c = d) ↔ _
  constructor
  · rintro ⟨k,h⟩
    rw [← rightPerm_zpow,← zpow_mul] at h
    exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [← rightPerm_zpow,← zpow_mul]
    exact h

theorem source_target_shift (c : Cos J) (k : ℤ) :
    rightMove J fx (rightMove J (fy^(3*k)) c) =
      rightMove J (fy^(4*k)) (rightMove J fx c) := by
  have e : fy^(3:ℤ) * fx = fx * fy^(4:ℤ) := by
    calc
      _ = fx * (fx⁻¹ * fy^(3:ℤ) * fx) := by group
      _ = _ := by rw [show fx⁻¹ * fy^(3:ℤ) * fx = fy^(4:ℤ) from pinch 1]
  rw [← rightMove_mul,comm_power_int fx 3 4 e k,rightMove_mul]

theorem edge_iff_target (c d : Cos J) :
    edgeOf J c = edgeOf J d ↔
      ∃ k : ℤ, rightMove J (fy^(4*k)) (rightMove J fx c) = rightMove J fx d := by
  rw [edge_iff_source]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [← source_target_shift,h]⟩
  · rintro ⟨k,h⟩
    refine ⟨k,(rightPerm J fx).injective ?_⟩
    change rightMove J fx (rightMove J (fy^(3*k)) c) = rightMove J fx d
    rwa [source_target_shift]

theorem offset_unique (hL : baseL ≤ J) (hproper : J ≠ ⊤) (c d : Cos J)
    {k l : ℤ} (hk : rightMove J (fy^k) c = d) (hl : rightMove J (fy^l) c = d) : k=l := by
  by_contra h
  have he := period_sub_of_eq J c k l (hk.trans hl.symm)
  exact (y_free J hL hproper c (k-l) (sub_ne_zero.mpr h)) he

theorem edge_unique_step (hL : baseL ≤ J) (hproper : J ≠ ⊤) (c d : Cos J)
    (he : edgeOf J c = edgeOf J d) :
    ∃! k : ℤ, rightMove J (fy^(3*k)) c = d ∧
      rightMove J (fy^(4*k)) (rightMove J fx c) = rightMove J fx d := by
  obtain ⟨k,hk⟩ := (edge_iff_source J c d).mp he
  refine ⟨k,⟨hk,by rw [← source_target_shift,hk]⟩,?_⟩
  intro l hl
  have e := offset_unique J hL hproper c d hl.1 hk
  omega

end
open Lean in
run_cmd do
  for n in [``edge_iff_source,``source_target_shift,``edge_iff_target,``offset_unique,``edge_unique_step] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartPorts
