import AK3RestartFarExceptionScan
import AK3RestartFarExceptionQTrace

namespace AK3.RestartFarException
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset AK3.RestartBands AK3.RestartPorts AK3.RestartFine
open AK3.RestartFine.Signatures (key tuple)

theorem key_congr (M : ℤ) {a b : Fin 6 → ℤ}
    (h : ∀ i, (a i) % M = (b i) % M) (i : Fin 10) :
    key M a i = key M b i := by
  apply Prod.ext
  · change (a (depLine i)+depTime i)%M = (b (depLine i)+depTime i)%M
    rw [Int.add_emod,Int.add_emod (b (depLine i)), h]
  · change (a (arrLine i)+arrTime i)%M = (b (arrLine i)+arrTime i)%M
    rw [Int.add_emod,Int.add_emod (b (arrLine i)), h]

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


theorem arbitrary_offsets (o : Fin 6 → ℤ) (h₀ : o 0 = 0) : 5 ≤ mass o := by
  have hred (i : Fin 6) : o i % 3 = reduced 3 (by decide) o i % 3 := by
    rw [show reduced 3 (by decide) o i = o i % 3 from reduced_mod 3 (by decide) o h₀ i,Int.emod_emod]
  have ek : key 3 o = key 3 (reduced 3 (by decide) o) := funext (key_congr 3 hred)
  have em : mass o = mass (reduced 3 (by decide) o) := by
    simp only [mass,label,balance,ek]; rfl
  rw [em]
  exact mod3_all _ _ _ _ _

noncomputable section
variable (J : Subgroup fQuot)
open AK3.RestartScalar AK3.RestartFamily

def normalizedOffset (i : Fin 6) : ℤ := vertexOffset J i - vertexOffset J 0

def weight (q : Cos J) : ℤ :=
  label (normalizedOffset J)
    ((offset J q-vertexOffset J 0)%3,(offset J (rightMove J fx q)-vertexOffset J 0)%3)

theorem actual_weight_bound (q : Cos J) :
    -1 ≤ weight J q ∧ weight J q ≤ 1 := label_bound _ _

private theorem weight_at_atom (hL : baseL ≤ J) (hp : J ≠ ⊤) (i : Fin 10) :
    weight J (departure J i) = label (normalizedOffset J) (key 3 (normalizedOffset J) i) := by
  unfold weight key
  rw [atom_step J hL i]
  simp only [departure,arrival,point_offset J hL hp,normalizedOffset,sub_eq_add_neg,add_right_comm]

theorem actual_weight_score (hL : baseL ≤ J) (hp : J ≠ ⊤) :
    5 ≤ -count J (weight J) (Q 2) (coset J 1) := by
  rw [q2_negative_atom_count J _ hL]
  simp only [weight_at_atom J hL hp]
  exact arbitrary_offsets _ (sub_self _)

end

open Lean in
run_cmd do
  for d in [``arbitrary_offsets,``actual_weight_bound,``actual_weight_score] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFarException
