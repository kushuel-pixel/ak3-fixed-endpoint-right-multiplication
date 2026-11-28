import AK3RestartActualPortsBands
import Mathlib.Data.Fintype.Card

namespace AK3.RestartPorts
open AK3.Class31Orbit (fQuot)
open AK3.RestartBands (baseL)
noncomputable section

private def portCode (m : ℕ) (hm : 0<m) (z : ℤ) : Fin m :=
  ⟨(z % (m:ℤ)).toNat,by
    have hpos : (0:ℤ)<(m:ℤ) := by exact_mod_cast hm
    have hz := Int.emod_lt_of_pos z hpos
    omega⟩

private theorem portCode_sound (m : ℕ) (hm : 0<m) (a b : ℤ)
    (h : portCode m hm a = portCode m hm b) : Int.ModEq (m:ℤ) a b := by
  have e := congrArg Fin.val h
  change (a % (m:ℤ)).toNat = (b % (m:ℤ)).toNat at e
  have hpos : (0:ℤ)<(m:ℤ) := by exact_mod_cast hm
  have ha := Int.emod_nonneg a (ne_of_gt hpos)
  have hb := Int.emod_nonneg b (ne_of_gt hpos)
  change a % (m:ℤ) = b % (m:ℤ)
  omega

theorem outgoing_capacity {I : Type} [Fintype I] (J : Subgroup fQuot)
    (hL : baseL ≤ J) (hp : J ≠ ⊤) (f : I → Fin 8)
    (he : Function.Injective (fun i => bandEdge J (f i)))
    (hl : ∀ i j, vertexLine J (srcIdx (f i)) = vertexLine J (srcIdx (f j))) :
    Fintype.card I ≤ 3 := by
  let C (i : I) : Fin 3 :=
    portCode 3 (by decide) (srcPhase (f i) + vertexOffset J (srcIdx (f i)))
  have inj : Function.Injective C := by
    intro i j h
    exact he ((band_outgoing J hL hp (f i) (f j)).mpr
      ⟨hl i j,portCode_sound 3 (by decide) _ _ h⟩)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective C inj

theorem incoming_capacity {I : Type} [Fintype I] (J : Subgroup fQuot)
    (hL : baseL ≤ J) (hp : J ≠ ⊤) (f : I → Fin 8)
    (he : Function.Injective (fun i => bandEdge J (f i)))
    (hl : ∀ i j, vertexLine J (dstIdx (f i)) = vertexLine J (dstIdx (f j))) :
    Fintype.card I ≤ 4 := by
  let C (i : I) : Fin 4 :=
    portCode 4 (by decide) (dstPhase (f i) + vertexOffset J (dstIdx (f i)))
  have inj : Function.Injective C := by
    intro i j h
    exact he ((band_incoming J hL hp (f i) (f j)).mpr
      ⟨hl i j,portCode_sound 4 (by decide) _ _ h⟩)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective C inj

end
open Lean in
run_cmd do
  for n in [``outgoing_capacity,``incoming_capacity] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartPorts
