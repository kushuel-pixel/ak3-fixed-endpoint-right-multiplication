import AK3RestartFineScan
import AK3RestartFineAtoms

namespace AK3.RestartFine.Signatures
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts

theorem key_congr (M : ℤ) {a b : Fin 6 → ℤ}
    (h : ∀ i, (a i) % M = (b i) % M) (i : Fin 10) :
    key M a i = key M b i := by
  apply Prod.ext
  · change (a (depLine i)+depTime i)%M = (b (depLine i)+depTime i)%M
    rw [Int.add_emod,Int.add_emod (b (depLine i)), h]
  · change (a (arrLine i)+arrTime i)%M = (b (arrLine i)+arrTime i)%M
    rw [Int.add_emod,Int.add_emod (b (arrLine i)), h]

theorem mass_congr (n M : ℤ) {a b : Fin 6 → ℤ}
    (h : ∀ i, (a i) % M = (b i) % M) :
    mass n M a = mass n M b := by
  have e : key M a = key M b := funext (key_congr M h)
  simp only [mass,label,balance,e]; rfl

private def residue (K : ℕ) (hk : 0 < K) (x : ℤ) : Fin K :=
  ⟨(x % K).toNat, by
    have hl : 0 ≤ x % (K:ℤ) := Int.emod_nonneg _ (by omega)
    have hh : x % (K:ℤ) < K := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private theorem residue_val (K : ℕ) (hk : 0 < K) (x : ℤ) :
    ((residue K hk x).val : ℤ) = x % K := by
  change (((x % (K:ℤ)).toNat : ℕ) : ℤ) = x % K
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private def reduced (K : ℕ) (hk : 0 < K) (o : Fin 6 → ℤ) : Fin 6 → ℤ :=
  tuple (residue K hk (o 1)) (residue K hk (o 2)) (residue K hk (o 3))
    (residue K hk (o 4)) (residue K hk (o 5))

private theorem reduced_mod (K : ℕ) (hk : 0 < K) (o : Fin 6 → ℤ) (h₀ : o 0 = 0) (i : Fin 6) :
    reduced K hk o i = o i % K := by
  fin_cases i
  · change (0:ℤ) = o 0 % (K:ℤ)
    rw [h₀,Int.zero_emod]
  · exact residue_val K hk (o 1)
  · exact residue_val K hk (o 2)
  · exact residue_val K hk (o 3)
  · exact residue_val K hk (o 4)
  · exact residue_val K hk (o 5)

private theorem mass_reduced (n : ℤ) (K : ℕ) (hk : 0 < K)
    (o : Fin 6 → ℤ) (h₀ : o 0 = 0) : mass n K o = mass n K (reduced K hk o) := by
  apply mass_congr n K
  intro i
  rw [reduced_mod K hk o h₀ i,Int.emod_emod]

private def bit (x : ℤ) : Fin 2 := ⟨((x % 8) / 4).toNat,by
  have h₀ := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have h₈ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  omega⟩
private theorem lift_residue (x : ℤ) (r : Fin 4) (h : residue 4 (by decide) x = r) :
    residue 8 (by decide) x = lift4 r (bit x) := by
  apply Fin.ext
  have e4 := residue_val 4 (by decide) x
  have e8 := residue_val 8 (by decide) x
  rw [h] at e4
  change (residue 8 (by decide) x).val = r.val + 4*((x % 8)/4).toNat
  omega

theorem negative_mass (o : Fin 6 → ℤ) (h₀ : o 0 = 0) : 5 ≤ mass (-1) 3 o := by
  have hh : mass (-1) 3 o = mass (-1) 3 (reduced 3 (by decide) o) :=
    mass_reduced (-1) 3 (by decide) o h₀
  rw [hh]
  exact mod3_minus _ _ _ _ _

theorem positive_mass (o : Fin 6 → ℤ) (h₀ : o 0 = 0) :
    5 ≤ mass 1 4 o ∨ 5 ≤ mass 1 8 o := by
  let b := residue 4 (by decide) (o 1)
  let c := residue 4 (by decide) (o 2)
  let d := residue 4 (by decide) (o 3)
  let e := residue 4 (by decide) (o 4)
  let f := residue 4 (by decide) (o 5)
  have h4 : mass 1 4 o = mass 1 4 (reduced 4 (by decide) o) :=
    mass_reduced 1 4 (by decide) o h₀
  have h8 : mass 1 8 o = mass 1 8 (reduced 8 (by decide) o) :=
    mass_reduced 1 8 (by decide) o h₀
  rcases mod4_all b c d e f with h | h | h
  · left
    rw [h4]
    exact h
  · right
    obtain ⟨hb,hc,hd,he,hf⟩ := h
    rw [h8]
    unfold reduced
    rw [lift_residue (o 1) 3 hb,lift_residue (o 2) 3 hc,lift_residue (o 3) 0 hd,
        lift_residue (o 4) 0 he,lift_residue (o 5) 0 hf]
    exact mod8_case1 _ _ _ _ _
  · right
    obtain ⟨hb,hc,hd,he,hf⟩ := h
    rw [h8]
    unfold reduced
    rw [lift_residue (o 1) 0 hb,lift_residue (o 2) 3 hc,lift_residue (o 3) 0 hd,
        lift_residue (o 4) 0 he,lift_residue (o 5) 1 hf]
    exact mod8_case2 _ _ _ _ _

noncomputable section
variable (J : Subgroup fQuot)
open AK3.RestartScalar AK3.RestartFamily

def normalizedOffset (i : Fin 6) : ℤ := vertexOffset J i - vertexOffset J 0

def weight (n M : ℤ) (q : Cos J) : ℤ :=
  label n M (normalizedOffset J)
    ((offset J q-vertexOffset J 0)%M,(offset J (rightMove J fx q)-vertexOffset J 0)%M)

theorem actual_weight_bound (n M : ℤ) (q : Cos J) :
    -1 ≤ weight J n M q ∧ weight J n M q ≤ 1 := label_bound _ _ _ _

private theorem weight_at_atom (hL : baseL ≤ J) (hp : J ≠ ⊤) (n M : ℤ) (i : Fin 10) :
    weight J n M (departure J i) = label n M (normalizedOffset J) (key M (normalizedOffset J) i) := by
  unfold weight key
  rw [atom_step J hL i]
  simp only [departure,arrival,point_offset J hL hp,normalizedOffset,sub_eq_add_neg,add_right_comm]

theorem actual_weight_score (hL : baseL ≤ J) (hp : J ≠ ⊤) (n M : ℤ) :
    count J (weight J n M) (P n) (coset J 1) + count J (weight J n M) (Q n) (coset J 1) =
    mass n M (normalizedOffset J) := by
  rw [atom_count_sum J _ hL n]
  simp only [weight_at_atom J hL hp,mass,form]

theorem near_mass (n : ℤ) (hn : n = -1 ∨ n = 1) :
    ∃ M : ℤ, 5 ≤ mass n M (normalizedOffset J) := by
  have h₀ : normalizedOffset J 0 = 0 := sub_self _
  rcases hn with rfl | rfl
  · exact ⟨3,negative_mass _ h₀⟩
  · rcases positive_mass _ h₀ with h | h
    · exact ⟨4,h⟩
    · exact ⟨8,h⟩

end
open Lean in
run_cmd do
  for d in [``negative_mass,``positive_mass,``actual_weight_score,``actual_weight_bound,``near_mass] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFine.Signatures
