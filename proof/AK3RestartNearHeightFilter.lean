import AK3RestartNearHeightUpper
import AK3RestartNearHeightResidue

namespace AK3.RestartNearHeight
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine
open AK3.RestartHistory AK3.RestartFamily AK3.RestartScalar Verify.AtomicSemantics
open AK3.RestartFine.Signatures (key tuple)
open AK3.RestartRefined (xCount)
noncomputable section
variable (J : Subgroup fQuot)

def normalizedOffset (i : Fin 6) : ℤ := vertexOffset J i-vertexOffset J 0

def weight (n a M : ℤ) (q : Cos J) : ℤ :=
  label n a M (normalizedOffset J)
    ((offset J q-vertexOffset J 0)%M,(offset J (rightMove J fx q)-vertexOffset J 0)%M)

theorem actual_weight_bound (n a M : ℤ) (q : Cos J) :
    -1 ≤ weight J n a M q ∧ weight J n a M q ≤ 1 := label_bound _ _ _ _ _

private theorem weight_at_atom (hL : baseL ≤ J) (hp : J ≠ ⊤) (n a M : ℤ) (i : Fin 10) :
    weight J n a M (departure J i) = label n a M (normalizedOffset J) (key M (normalizedOffset J) i) := by
  unfold weight key
  rw [atom_step J hL i]
  simp only [departure,arrival,point_offset J hL hp,normalizedOffset,sub_eq_add_neg,add_right_comm]

theorem value_mass (hL : baseL ≤ J) (hp : J ≠ ⊤) (n a s M : ℤ) :
    scalarValue J (weight J n a M) n s = mass n a s M (normalizedOffset J) := by
  unfold scalarValue
  rw [full_count J _ hL]
  have e : (fun i => weight J n a M (departure J i)) = labels n a M (normalizedOffset J) :=
    funext (weight_at_atom J hL hp n a M)
  rw [e,mass]

theorem actual_scalar_upper (hL : baseL ≤ J) (n height : ℤ) (s : Frame) (hh : History J (frame n) s)
    (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v)=(1,height)) (small : xCount v ≤ 3)
    (e : ℤ) (he : e ≠ 0) (bad : g*(FreeGroup.mk v)^e*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2})
    (w : Cos J → ℤ) (bw : ∀ q,-1 ≤ w q ∧ w q ≤ 1) :
    form n height (fun i => w (departure J i)) ≤ 3 := by
  have b := actual_signed_upper J w bw hL n height s hh g v hv e he bad
  unfold scalarValue at b
  rw [full_count J w hL] at b
  omega

theorem actual_near_filter (hL : baseL ≤ J) (hp : J ≠ ⊤) (n height : ℤ) (hn : n = -1 ∨ n=1)
    (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word)
    (hv : expPair (FreeGroup.mk v)=(1,height)) (small : xCount v ≤ 3)
    (e : ℤ) (he : e ≠ 0) (bad : g*(FreeGroup.mk v)^e*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    (n = -1 ∧ (height=0 ∨ height=1)) ∨ (n=1 ∧ (height= -2 ∨ height= -1 ∨ height=0)) := by
  apply scalar_filter n height (normalizedOffset J) (sub_self _) hn
  intro a M
  have b := actual_signed_upper J (weight J n a M) (actual_weight_bound J n a M) hL n height s hh g v hv e he bad
  rw [value_mass J hL hp] at b
  omega

end
open Lean in
run_cmd do
  for d in [``value_mass,``actual_scalar_upper,``actual_near_filter] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
