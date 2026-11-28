import AK3RestartFineAtoms

namespace AK3.RestartFarException
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartScalar
open AK3.RestartFamily AK3.RestartRefined AK3.RestartP0 AK3.RestartFine
noncomputable section
variable (J : Subgroup fQuot) (w : Cos J → ℤ)

private theorem dep_one : coset J 1 = departure J 1 := by
  change coset J 1 = coset J (fy^(-3:ℤ)*fy^(3:ℤ))
  rw [← zpow_add]
  rfl

private theorem repU : rawU =
    Verify.x*(Verify.x*Verify.x*Verify.y^(-5:ℤ)*Verify.x⁻¹*Verify.y^(5:ℤ))*Verify.x⁻¹ := by
  unfold rawU
  rw [show Verify.x^(2:ℤ) = Verify.x*Verify.x by rfl]

private theorem count_U_from (c : Cos J)
    (close : rightMove J (fPi rawU) c = c) :
    count J w rawU c =
      w (rightMove J fx c) +
      w (rightMove J fx (rightMove J fx c)) -
      w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ))
        (rightMove J fx (rightMove J fx (rightMove J fx c))))) := by
  rw [repU] at close ⊢
  simp only [count_mul,count_x,count_X,count_y_zpow,map_mul,map_inv,map_zpow,
    rightMove_mul,add_zero] at close ⊢
  simp only [show fPi Verify.x = fx by rfl,show fPi Verify.y = fy by rfl] at close ⊢
  rw [close]
  ring

private theorem inverse_x (a b : Cos J) (h : rightMove J fx a = b) :
    rightMove J fx⁻¹ b = a := by
  rw [← h,← rightMove_mul,mul_inv_cancel,rightMove_one]

private theorem count_U (hL : baseL ≤ J) :
    count J w rawU (coset J 1) =
      w (departure J 4) + w (departure J 5) - w (departure J 6) := by
  have u : fPi rawU ∈ J := by rw [rawU_image]; exact hL (Subgroup.subset_closure (by simp))
  have close := (rightPerm_base_iff J _).2 u
  rw [count_U_from J w (coset J 1) close,dep_one J,atom_step J hL 1,
    show arrival J 1 = departure J 4 by rfl]
  change w (departure J 4) + w (rightMove J fx (departure J 4)) - _ = _
  rw [atom_step J hL 4,show arrival J 4 = departure J 5 by rfl]
  rw [atom_step J hL 5]
  change w (departure J 4) + w (departure J 5) -
    w (rightMove J fx⁻¹ (rightMove J (fy^(-5:ℤ)) (point J 3 0))) = _
  rw [point_shift]
  change w (departure J 4) + w (departure J 5) - w (rightMove J fx⁻¹ (arrival J 6)) = _
  rw [inverse_x J _ _ (atom_step J hL 6)]


theorem q2_negative_atom_count (hL : baseL ≤ J) :
    -count J w (Q 2) (coset J 1) =
    w (departure J 1) - w (departure J 2) - w (departure J 3) +
      2*w (departure J 7) + 2*w (departure J 8) - 2*w (departure J 9) := by
  let c := coset J 1
  have closeP : rightMove J (fPi P0) c = c := by rw [p_image,rightMove_one]
  have u : U ∈ J := hL (Subgroup.subset_closure (by simp))
  have closeU : rightMove J (fPi rawU) c = c :=
    (rightPerm_base_iff J _).2 (by rw [rawU_image]; exact u)
  have power : rawU^(2:ℤ) = rawU*rawU := by rw [show (2:ℤ) = ((2:ℕ):ℤ) by decide,zpow_natCast,pow_two]
  have pe : count J w (P 2) c = count J w P0 c + 2*count J w rawU c := by
    rw [P,power,count_mul,closeP,count_mul,closeU]
    ring
  have all := atom_count_sum J w hL 2
  have cc : A6 J = departure J 0 := by
    change rightMove J (fy^(3:ℤ)) (coset J 1) = _
    rw [dep_one J]
    exact point_shift J 0 3 3
  change count J w (P 2) c + count J w (Q 2) c = _ at all
  have ea : w (AK3.RestartScalar.base J) = w (departure J 1) := congrArg w (dep_one J)
  have p : count J w P0 c = w (departure J 0) - w (departure J 1) := by
    have h := p_weight J w
    simpa only [cc,ea] using h
  rw [pe,p,count_U J w hL] at all
  have eq : (w (departure J 0)-w (departure J 1)+
      2*(w (departure J 4)+w (departure J 5)-w (departure J 6))) +
      count J w (Q 2) (coset J 1) =
      w (departure J 0)-2*w (departure J 1)+w (departure J 2)+w (departure J 3)+
        2*(w (departure J 4)+w (departure J 5)-w (departure J 6)-
        w (departure J 7)-w (departure J 8)+w (departure J 9)) := all
  calc
    -count J w (Q 2) (coset J 1) = (w (departure J 0)-w (departure J 1)+
        2*(w (departure J 4)+w (departure J 5)-w (departure J 6))) -
      ((w (departure J 0)-w (departure J 1)+
        2*(w (departure J 4)+w (departure J 5)-w (departure J 6))) + count J w (Q 2) (coset J 1)) := by ring
    _ = (w (departure J 0)-w (departure J 1)+
        2*(w (departure J 4)+w (departure J 5)-w (departure J 6))) - (w (departure J 0)-2*w (departure J 1)+w (departure J 2)+w (departure J 3)+
        2*(w (departure J 4)+w (departure J 5)-w (departure J 6)-
        w (departure J 7)-w (departure J 8)+w (departure J 9))) := by rw [eq]
    _ = _ := by ring

end
open Lean in
run_cmd do
  let used ← Lean.collectAxioms ``q2_negative_atom_count
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartFarException
