import AK3RestartSeedChains
import AK3RestartActualPortsBands
import Mathlib.Data.Finsupp.SMul

namespace AK3.RestartFamily
open AK3.Class31Orbit (fQuot)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts
noncomputable section
variable (J : Subgroup fQuot)

theorem edge_weight_bounds (c : Cos J) (e : Edges J) :
    0 ≤ edgeWeight J c e ∧ edgeWeight J c e ≤ 1 := by
  classical
  rw [edgeWeight,Finsupp.single_apply]
  split <;> decide

private theorem same_band1_w (i : Fin 8) (ne : bandEdge J i ≠ bandEdge J 1) :
    edgeWeight J (bandStart J i) (bandEdge J 1) = 0 := by
  classical
  unfold edgeWeight
  rw [Finsupp.single_apply]
  exact ite_eq_right ne

private theorem no_31 (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    bandEdge J 3 ≠ bandEdge J 1 := by
  intro e
  have h := ((band_outgoing J hL hp 3 1).1 e).2
  change Int.ModEq 3 (1+vertexOffset J 1) (0+vertexOffset J 1) at h
  exact (by decide : ¬ Int.ModEq 3 1 0) (Int.ModEq.add_right_cancel' _ h)

private theorem no_61 (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    bandEdge J 6 ≠ bandEdge J 1 := by
  intro e
  have h := ((band_outgoing J hL hp 6 1).1 e).2
  change Int.ModEq 3 (2+vertexOffset J 1) (0+vertexOffset J 1) at h
  exact (by decide : ¬ Int.ModEq 3 2 0) (Int.ModEq.add_right_cancel' _ h)

private theorem no_71 (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    bandEdge J 7 ≠ bandEdge J 1 := by
  intro e
  have h := ((band_incoming J hL hp 7 1).1 e).2
  change Int.ModEq 4 (-7+vertexOffset J 2) (0+vertexOffset J 2) at h
  exact (by decide : ¬ Int.ModEq 4 (-7) 0) (Int.ModEq.add_right_cancel' _ h)

theorem band1_controls (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    2 ≤ (Cbase J U - Cbase J W) (bandEdge J 1) ∧
      (-1 ≤ Cbase J V0 (bandEdge J 1) ∧ Cbase J V0 (bandEdge J 1) ≤ 2) := by
  let e := bandEdge J 1
  have v₁ : w1 J e = 1 := Finsupp.single_eq_same
  have v₃ : w3 J e = 0 := same_band1_w J 3 (no_31 J hL hp)
  have v₆ : w6 J e = 0 := same_band1_w J 6 (no_61 J hL hp)
  have v₇ : w7 J e = 0 := same_band1_w J 7 (no_71 J hL hp)
  have h₀ : 0 ≤ w0 J e ∧ w0 J e ≤ 1 := edge_weight_bounds J (bandStart J 0) e
  have h₂ : 0 ≤ w2 J e := (edge_weight_bounds J (bandStart J 2) e).1
  have h₄ : 0 ≤ w4 J e ∧ w4 J e ≤ 1 := edge_weight_bounds J (bandStart J 4) e
  have h₅ : 0 ≤ w5 J e ∧ w5 J e ≤ 1 := edge_weight_bounds J (bandStart J 5) e
  obtain ⟨hu,hv,hw⟩ := seed_chains J hL
  rw [hu,hv,hw]
  change 2 ≤ (_ : Chains J) e ∧ (-1 ≤ (_ : Chains J) e ∧ (_ : Chains J) e ≤ 2)
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.neg_apply,v₁,v₃,v₆,v₇]
  omega

theorem band1_outside (hL : baseL ≤ J) (hp : J ≠ ⊤) (n : ℤ) (hn : 2 ≤ n.natAbs) :
    let d := (Cbase J V0+n • (Cbase J U-Cbase J W)) (bandEdge J 1)
    ¬ (-1 ≤ d ∧ d ≤ 2) := by
  dsimp only
  intro good
  obtain ⟨u,v⟩ := band1_controls J hL hp
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Int.zsmul_eq_mul] at good
  by_cases h : 0 ≤ n
  · have nn : 2 ≤ n := by have h' := Int.natAbs_of_nonneg h; omega
    have t := mul_le_mul_of_nonneg_left u h
    omega
  · have nn : n ≤ -2 := by have h' := Int.ofNat_natAbs_of_nonpos (show n≤0 by omega); omega
    have t := mul_le_mul_of_nonpos_left u (show n≤0 by omega)
    omega

end
open Lean in
run_cmd do
  for d in [``edge_weight_bounds,``band1_controls,``band1_outside] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFamily
