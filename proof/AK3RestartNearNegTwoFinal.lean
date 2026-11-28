import AK3RestartNearHeightFilter
import AK3RestartNearNegTwoScan
import AK3RestartNearNegTwoGeometry

namespace AK3.RestartNearHeight
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine
open AK3.RestartHistory AK3.RestartFamily Verify.AtomicSemantics
open AK3.RestartFine.Signatures (Code key tuple)
open AK3.RestartRefined (xCount)
noncomputable section
variable (J : Subgroup fQuot)

private def mod4Fin (x : ℤ) : Fin 4 := ⟨(x%4).toNat,by
  have hl := Int.emod_nonneg x (by decide : (4:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos x (by decide : (0:ℤ)<4)
  omega⟩
private theorem mod4Fin_val (x : ℤ) :
    ((mod4Fin x).val : ℤ) = x%4 :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))

private def residues (o : Fin 6 → ℤ) : Fin 6 → ℤ :=
  tuple (mod4Fin (o 1)) (mod4Fin (o 2)) (mod4Fin (o 3)) (mod4Fin (o 4)) (mod4Fin (o 5))

private theorem residues_eq (o : Fin 6 → ℤ) (h₀ : o 0 = 0) (i : Fin 6) :
    residues o i = o i % 4 := by
  fin_cases i
  · change (0:ℤ) = o 0 % 4
    rw [h₀,Int.zero_emod]
  · exact mod4Fin_val (o 1)
  · exact mod4Fin_val (o 2)
  · exact mod4Fin_val (o 3)
  · exact mod4Fin_val (o 4)
  · exact mod4Fin_val (o 5)

private theorem selected_row (o : Fin 6 → ℤ) (h₀ : o 0=0) (h : mass 1 (-2) (-2) 4 o ≤ 3) :
    residues o = residualRow₁ ∨ residues o = residualRow₂ := by
  have m := mass_congr 1 (-2) (-2) 4 (a:=o) (b:=residues o) (fun i => by
    rw [residues_eq o h₀ i,Int.emod_emod])
  have hc : 5 ≤ mass 1 (-2) (-2) 4 (residues o) ∨ residues o = residualRow₁ ∨ residues o = residualRow₂ :=
    residual_scan _ _ _ _ _
  rw [m] at h
  rcases hc with bad | good
  · omega
  · exact good

private def pointKey (q : Cos J) : Code :=
  ((offset J q-vertexOffset J 0)%4,(offset J (rightMove J fx q)-vertexOffset J 0)%4)

private theorem pointKey_atom (hL : baseL ≤ J) (hp : J ≠ ⊤) (i : Fin 10) :
    pointKey J (departure J i) = key 4 (normalizedOffset J) i := by
  unfold pointKey key
  rw [atom_step J hL i]
  simp only [departure,arrival,point_offset J hL hp,normalizedOffset,sub_eq_add_neg,add_right_comm]

private theorem pointKey_row (hL : baseL ≤ J) (hp : J ≠ ⊤) (o : Fin 6 → ℤ)
    (hh : residues (normalizedOffset J) = o) (i : Fin 10) :
    pointKey J (departure J i) = key 4 o i := by
  rw [pointKey_atom J hL hp]
  apply key_congr 4
  intro v
  rw [← hh,residues_eq (normalizedOffset J) (sub_self _) v,Int.emod_emod]

private theorem force_pair (o : Fin 6 → ℤ) (neg pos : Fin 10) (fixedNeg : Code)
    (kmap : ∀ i, pointKey J (departure J i) = key 4 o i)
    (support : ∀ i, key 4 o i = key 4 o neg → i=neg ∨ i=pos)
    (witness_score : form 1 (-2) (fun i => if i=neg then -1 else if key 4 o i=fixedNeg then -1 else 1) = 5)
    (upper : ∀ w : Cos J → ℤ, (∀ q, -1 ≤ w q ∧ w q ≤ 1) →
      form 1 (-2) (fun i => w (departure J i)) ≤ 3) :
    departure J neg = departure J pos := by
  classical
  by_contra apart
  let w : Cos J → ℤ := fun q => if q=departure J neg then -1 else if pointKey J q=fixedNeg then -1 else 1
  have bw (q) : -1 ≤ w q ∧ w q ≤ 1 := by
    dsimp only [w]
    split
    · decide
    · split <;> decide
  have ev (i : Fin 10) :
      w (departure J i) = if i=neg then -1 else if key 4 o i=fixedNeg then -1 else 1 := by
    by_cases h : i=neg
    · subst i
      simp [w]
    · have hne : departure J i ≠ departure J neg := by
        intro hit
        have kk := congrArg (pointKey J) hit
        rw [kmap i,kmap neg] at kk
        rcases support i kk with ni | pi
        · exact h ni
        · exact apart (hit.symm.trans (congrArg (departure J) pi))
      simp only [w,ite_eq_right hne,ite_eq_right h,kmap i]
  have t := upper w bw
  rw [funext ev,witness_score] at t
  omega

theorem neg_two_excludes (hL : baseL ≤ J) (hp : J ≠ ⊤)
    (s : Frame) (hh : History J (frame 1) s) (g : Verify.F) (v : Word)
    (hv : expPair (FreeGroup.mk v)=(1,-2)) (small : xCount v ≤ 3)
    (e : ℤ) (he : e ≠ 0) :
    g*(FreeGroup.mk v)^e*g⁻¹ ∉ Subgroup.closure {(actual s).1,(actual s).2} := by
  intro bad
  have upper (w : Cos J → ℤ) (bw : ∀ q,-1 ≤ w q ∧ w q ≤ 1) :
      form 1 (-2) (fun i => w (departure J i)) ≤ 3 :=
    actual_scalar_upper J hL 1 (-2) s hh g v hv small e he bad w bw
  have hi := actual_signed_upper J (weight J 1 (-2) 4) (actual_weight_bound J 1 (-2) 4)
    hL 1 (-2) s hh g v hv e he bad
  rw [value_mass J hL hp] at hi
  have hmass : mass 1 (-2) (-2) 4 (normalizedOffset J) ≤ 3 := by omega
  rcases selected_row (normalizedOffset J) (sub_self _) hmass with row | row
  · have kk := pointKey_row J hL hp _ row
    have a := force_pair J residualRow₁ 3 5 (0,0) kk (by decide +kernel) (by decide +kernel) upper
    have b := force_pair J residualRow₁ 6 8 (0,0) kk (by decide +kernel) (by decide +kernel) upper
    exact residue_one_impossible J hL hp a b
  · have kk := pointKey_row J hL hp _ row
    have a := force_pair J residualRow₂ 2 8 (3,2) kk (by decide +kernel) (by decide +kernel) upper
    have b := force_pair J residualRow₂ 3 7 (3,2) kk (by decide +kernel) (by decide +kernel) upper
    have c := force_pair J residualRow₂ 9 5 (3,2) kk (by decide +kernel) (by decide +kernel) upper
    exact residue_two_impossible J hL hp a b c.symm

theorem actual_near_filter_nonzero (hL : baseL ≤ J) (hp : J ≠ ⊤) (n height : ℤ)
    (hn : n = -1 ∨ n=1) (hs : height ≠ 0) (s : Frame) (hh : History J (frame n) s)
    (g : Verify.F) (v : Word) (hv : expPair (FreeGroup.mk v)=(1,height)) (small : xCount v ≤ 3)
    (e : ℤ) (he : e ≠ 0) (bad : g*(FreeGroup.mk v)^e*g⁻¹ ∈ Subgroup.closure {(actual s).1,(actual s).2}) :
    (n = -1 ∧ height=1) ∨ (n=1 ∧ height= -1) := by
  have f := actual_near_filter J hL hp n height hn s hh g v hv small e he bad
  rcases f with ⟨n₀,h₀ | h₁⟩ | ⟨n₁,h₀ | h₁ | h₂⟩
  · exact False.elim (hs h₀)
  · exact Or.inl ⟨n₀,h₁⟩
  · subst n
    subst height
    exact False.elim (neg_two_excludes J hL hp s hh g v hv small e he bad)
  · exact Or.inr ⟨n₁,h₁⟩
  · exact False.elim (hs h₂)

end
open Lean in
run_cmd do
  for d in [``neg_two_excludes,``actual_near_filter_nonzero] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
