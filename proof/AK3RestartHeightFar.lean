import AK3RestartHeightBand

namespace AK3.RestartHeightOne
open AK3.Class31Orbit (fQuot)
open AK3.RestartCoset AK3.RestartHistory AK3.RestartFamily AK3.RestartBands AK3.RestartPorts
open Verify.AtomicSemantics
open AK3.RestartRefined (xCount)
noncomputable section

private theorem beta_ne_zero (n height : ℤ) (h : 2 ≤ n.natAbs) : beta n height ≠ 0 := by
  intro e
  have ep : n*height = -1 := by unfold beta at e; omega
  have eabs : n.natAbs * height.natAbs = 1 := by
    have ea := congrArg Int.natAbs ep
    rw [Int.natAbs_mul] at ea
    exact ea
  have d : n.natAbs ∣ 1 := ⟨height.natAbs,eabs.symm⟩
  have he : n.natAbs = 1 := Nat.dvd_one.mp d
  omega

theorem scalar_far_filter (n height a b : ℤ) (ha₁ : 1 ≤ a) (ha₂ : a ≤ 2)
    (hb₁ : -1 ≤ b) (hb₂ : b ≤ 2) (hn : 2 ≤ n.natAbs)
    (good : -1 ≤ a+beta n height*(b+(n-1)*a+n) ∧ a+beta n height*(b+(n-1)*a+n) ≤ 2) :
    n=2 ∧ height = -1 := by
  let l := b+(n-1)*a+n
  let k := beta n height
  change -1 ≤ a+k*l ∧ a+k*l ≤ 2 at good
  have ne : k ≠ 0 := beta_ne_zero n height hn
  by_cases h : 0 ≤ n
  · have hpos : 2 ≤ n := by
      have e := Int.natAbs_of_nonneg h
      omega
    have hla : n-1 ≤ (n-1)*a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha₁ (show 0 ≤ n-1 by omega)
    have hl : 2*n-2 ≤ l := by dsimp only [l]; omega
    have hl0 : 0 ≤ l := by omega
    have hk : k ≤ -1 := by
      by_contra e
      have kp : 1 ≤ k := by omega
      have t := mul_le_mul_of_nonneg_right kp hl0
      rw [one_mul] at t
      omega
    have t := mul_le_mul_of_nonneg_right hk hl0
    rw [neg_one_mul] at t
    have h2 : n=2 := by omega
    have hek : k= -1 := by
      by_contra e
      have kk : k≤ -2 := by omega
      have tt := mul_le_mul_of_nonneg_right kk hl0
      rw [neg_mul] at tt
      omega
    refine ⟨h2,?_⟩
    have e : 1+n*height = -1 := hek
    rw [h2] at e
    omega
  · have hneg : n≤ -2 := by
      have e := Int.ofNat_natAbs_of_nonpos (show n≤0 by omega)
      omega
    have hla : (n-1)*a ≤ (-3:ℤ)*a :=
      mul_le_mul_of_nonneg_right (by omega) (show 0≤a by omega)
    have hl : l ≤ (-3:ℤ)*a := by dsimp only [l]; omega
    have hl0 : l ≤ 0 := by omega
    by_cases hk : 1 ≤ k
    · have t := mul_le_mul_of_nonpos_right hk hl0
      rw [one_mul] at t
      omega
    · have hk' : k≤ -1 := by omega
      have t := mul_le_mul_of_nonpos_right hk' hl0
      rw [neg_one_mul] at t
      omega

variable (J : Subgroup fQuot)

theorem band_one_relation (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    let k := bandEdge J 1
    let a := Cbase J U k
    let b := Cbase J V0 k
    (1 ≤ a ∧ a ≤ 2) ∧ (-1 ≤ b ∧ b ≤ 2) ∧ (Cbase J U - Cbase J W) k = a+1 := by
  have h3 : bandEdge J 3 ≠ bandEdge J 1 := by
    intro e
    have h := ((band_outgoing J hL hp 3 1).1 e).2
    change Int.ModEq 3 (1+vertexOffset J 1) (0+vertexOffset J 1) at h
    exact (by decide : ¬ Int.ModEq 3 1 0) (Int.ModEq.add_right_cancel' _ h)
  have h6 : bandEdge J 6 ≠ bandEdge J 1 := by
    intro e
    have h := ((band_outgoing J hL hp 6 1).1 e).2
    change Int.ModEq 3 (2+vertexOffset J 1) (0+vertexOffset J 1) at h
    exact (by decide : ¬ Int.ModEq 3 2 0) (Int.ModEq.add_right_cancel' _ h)
  have h7 : bandEdge J 7 ≠ bandEdge J 1 := by
    intro e
    have h := ((band_incoming J hL hp 7 1).1 e).2
    change Int.ModEq 4 (-7+vertexOffset J 2) (0+vertexOffset J 2) at h
    exact (by decide : ¬ Int.ModEq 4 (-7) 0) (Int.ModEq.add_right_cancel' _ h)
  have hz (i : Fin 8) (hne : bandEdge J i ≠ bandEdge J 1) :
      edgeWeight J (bandStart J i) (bandEdge J 1) = 0 := by
    classical
    unfold edgeWeight
    rw [Finsupp.single_apply]
    exact ite_eq_right hne
  have v₁ : w1 J (bandEdge J 1) = 1 := Finsupp.single_eq_same
  have h₂ : 0 ≤ w2 J (bandEdge J 1) ∧ w2 J (bandEdge J 1) ≤ 1 :=
    edge_weight_bounds J (bandStart J 2) (bandEdge J 1)
  obtain ⟨hu,_,hw⟩ := seed_chains J hL
  have hb := (band1_controls J hL hp).2
  dsimp only
  refine ⟨?_,hb,?_⟩
  · rw [hu]
    simp only [Finsupp.add_apply,Finsupp.sub_apply,v₁,show w3 J (bandEdge J 1)=0 from hz 3 h3]
    omega
  · rw [hu,hw]
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.neg_apply,v₁,
      show w6 J (bandEdge J 1)=0 from hz 6 h6,show w7 J (bandEdge J 1)=0 from hz 7 h7]
    omega

theorem band_far_filter (hL : baseL ≤ J) (hp : J ≠ ⊤) (n height : ℤ)
    (hn : 2 ≤ n.natAbs) (good : inBand J n height) : n=2 ∧ height = -1 := by
  let k := bandEdge J 1
  let a := Cbase J U k
  let b := Cbase J V0 k
  obtain ⟨ha,hb,hs⟩ := band_one_relation J hL hp
  have e : eta J n height k = a+beta n height*(b+(n-1)*a+n) := by
    unfold eta
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,Int.zsmul_eq_mul]
    change a + beta n height * (b - a + n * (Cbase J U k - Cbase J W k)) = _
    have he : Cbase J U k-Cbase J W k = a+1 := hs
    rw [he]
    ring
  have gg := good k
  rw [e] at gg
  exact scalar_far_filter n height a b ha.1 ha.2 hb.1 hb.2 hn gg

theorem actual_far_filter (hL : baseL ≤ J) (hp : J ≠ ⊤) (n height : ℤ)
    (hn : 2 ≤ n.natAbs) (s : Frame) (hh : History J (frame n) s) (g : Verify.F) (v : Word)
    (hv : expPair (FreeGroup.mk v) = (1,height)) (small : xCount v ≤ 3) (e : ℤ) (he : e≠0)
    (bad : g * (FreeGroup.mk v)^e * g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    n=2 ∧ height = -1 :=
  band_far_filter J hL hp n height hn (actual_signed_band J hL n height s hh g v hv small e he bad)

end
open Lean in
run_cmd do
  for d in [``scalar_far_filter,``band_one_relation,``actual_far_filter] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartHeightOne
