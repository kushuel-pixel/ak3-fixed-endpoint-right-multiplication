import AK3RestartNearHeightFixed

namespace AK3.RestartNearHeight
open AK3.RestartFine
open AK3.RestartFine.Signatures (key tuple)

theorem key_congr (M : ℤ) {a b : Fin 6 → ℤ}
    (h : ∀ i, (a i) % M = (b i) % M) (i : Fin 10) :
    key M a i = key M b i := by
  apply Prod.ext
  · change (a (depLine i)+depTime i)%M = (b (depLine i)+depTime i)%M
    rw [Int.add_emod,Int.add_emod (b (depLine i)), h]
  · change (a (arrLine i)+arrTime i)%M = (b (arrLine i)+arrTime i)%M
    rw [Int.add_emod,Int.add_emod (b (arrLine i)), h]

theorem mass_congr (n anchor s M : ℤ) {a b : Fin 6 → ℤ}
    (h : ∀ i, (a i) % M = (b i) % M) :
    mass n anchor s M a = mass n anchor s M b := by
  have e : key M a = key M b := funext (key_congr M h)
  have eb (c : ℤ × ℤ) : balance n anchor M a c = balance n anchor M b c := by
    unfold balance
    rw [e]
  have el (c : ℤ × ℤ) : label n anchor M a c = label n anchor M b c := by
    unfold label
    rw [eb]
  have ee : labels n anchor M a = labels n anchor M b := by
    funext i
    unfold labels
    rw [e,el]
  unfold mass
  rw [ee]

private def residue (K : ℕ) (hk : 0 < K) (x : ℤ) : Fin K :=
  ⟨(x % K).toNat, by
    have hl : 0 ≤ x % (K:ℤ) := Int.emod_nonneg _ (by omega)
    have hh : x % (K:ℤ) < K := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private theorem residue_val (K : ℕ) (hk : 0 < K) (x : ℤ) :
    ((residue K hk x).val : ℤ) = x % K := by
  change (((x % (K:ℤ)).toNat : ℕ) : ℤ) = x % K
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

def reduced (K : ℕ) (hk : 0 < K) (o : Fin 6 → ℤ) : Fin 6 → ℤ :=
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

private theorem mass_reduced (n anchor s : ℤ) (K : ℕ) (hk : 0 < K)
    (o : Fin 6 → ℤ) (h₀ : o 0 = 0) : mass n anchor s K o = mass n anchor s K (reduced K hk o) := by
  apply mass_congr n anchor s K
  intro i
  rw [reduced_mod K hk o h₀ i,Int.emod_emod]


theorem all_residues (n anchor s : ℤ) (K : ℕ) (hk : 0<K)
    (o : Fin 6 → ℤ) (h₀ : o 0=0) (cert : ∀ b c d e f : Fin K, 5 ≤ mass n anchor s K (tuple b c d e f)) :
    5 ≤ mass n anchor s K o := by
  rw [mass_reduced n anchor s K hk o h₀]
  exact cert _ _ _ _ _

theorem all_ray (n a d t : ℤ) (o : Fin 6 → ℤ) (h₀ : o 0=0) (ht : 0≤t)
    (cert : ∀ b c d' e f : Fin 2, 5 ≤ mass n a a 2 (tuple b c d' e f) ∧
      mass n a a 2 (tuple b c d' e f) ≤ mass n a (a+d) 2 (tuple b c d' e f)) :
    5 ≤ mass n a (a+d*t) 2 o := by
  have he : mass n a (a+d*t) 2 o = mass n a (a+d*t) 2 (reduced 2 (by decide) o) :=
    mass_reduced n a _ 2 (by decide) o h₀
  rw [he]
  have h : 5 ≤ mass n a a 2 (reduced 2 (by decide) o) ∧
      mass n a a 2 (reduced 2 (by decide) o) ≤ mass n a (a+d) 2 (reduced 2 (by decide) o) :=
    cert _ _ _ _ _
  exact mass_ray n a d t 2 _ ht h.1 h.2

theorem scalar_filter (n s : ℤ) (o : Fin 6 → ℤ) (h₀ : o 0=0) (hn : n = -1 ∨ n = 1)
    (ok : ∀ a M : ℤ, mass n a s M o ≤ 3) :
    (n = -1 ∧ (s=0 ∨ s=1)) ∨ (n=1 ∧ (s= -2 ∨ s= -1 ∨ s=0)) := by
  rcases hn with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    by_contra bad
    by_cases h : s ≤ -2
    · have ex := all_ray (-1) (-2) (-1) (-2-s) o h₀ (by omega) minus_down
      rw [show (-2:ℤ)+(-1)*(-2-s)=s by ring] at ex
      have lim := ok (-2) 2
      omega
    by_cases h : 3 ≤ s
    · have ex := all_ray (-1) 3 1 (s-3) o h₀ (by omega) minus_up
      rw [show (3:ℤ)+1*(s-3)=s by ring] at ex
      have lim := ok 3 2
      omega
    have ee : s = -1 ∨ s=2 := by omega
    rcases ee with rfl | rfl
    · have ex : 5 ≤ mass (-1) (-1) (-1) 3 o := all_residues (-1) (-1) (-1) 3 (by decide) o h₀ minus_neg
      have lim := ok (-1) 3
      omega
    · have ex : 5 ≤ mass (-1) 2 2 3 o := all_residues (-1) 2 2 3 (by decide) o h₀ minus_two
      have lim := ok 2 3
      omega
  · right
    refine ⟨rfl,?_⟩
    by_contra bad
    by_cases h : s ≤ -4
    · have ex := all_ray 1 (-4) (-1) (-4-s) o h₀ (by omega) plus_down
      rw [show (-4:ℤ)+(-1)*(-4-s)=s by ring] at ex
      have lim := ok (-4) 2
      omega
    by_cases h : 3 ≤ s
    · have ex := all_ray 1 3 1 (s-3) o h₀ (by omega) plus_up
      rw [show (3:ℤ)+1*(s-3)=s by ring] at ex
      have lim := ok 3 2
      omega
    have ee : s = -3 ∨ s=1 ∨ s=2 := by omega
    rcases ee with rfl | rfl | rfl
    · have ex : 5 ≤ mass 1 (-3) (-3) 4 o := all_residues 1 (-3) (-3) 4 (by decide) o h₀ plus_negthree
      have lim := ok (-3) 4
      omega
    · have ex : 5 ≤ mass 1 1 1 3 o := all_residues 1 1 1 3 (by decide) o h₀ plus_one
      have lim := ok 1 3
      omega
    · have ex : 5 ≤ mass 1 2 2 3 o := all_residues 1 2 2 3 (by decide) o h₀ plus_two
      have lim := ok 2 3
      omega

open Lean in
run_cmd do
  for d in [``scalar_filter,``all_residues,``all_ray] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartNearHeight
