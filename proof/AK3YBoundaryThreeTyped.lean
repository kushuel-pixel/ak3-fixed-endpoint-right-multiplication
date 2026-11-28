import AK3YBoundaryThreeCore

namespace AK3.PhaseThree
open AK3.LeadingN (leadingMiddle)
open AK3.YCycle (leadingMiddle_change_powers)
open AK3.RestartExit (rowsGroup basisRun lastBlock)
noncomputable section

variable {G : Type*} [Group G]

theorem reframe_double (s δ a b : G) (i t : ℤ) (hr : a⁻¹*b=s^i*δ*s^t) :
    (a*s^i)⁻¹*(b*s^(-t))=δ := by
  rw [mul_inv_rev,zpow_neg]
  calc
    _ = (s^i)⁻¹*(a⁻¹*b)*(s^t)⁻¹ := by group
    _ = _ := by rw [hr]; group

theorem starts_inside_double (J : Subgroup G) (s δ a b : G) (i t : ℤ)
    (hs : s∈J) (ht : δ*s*δ⁻¹∈J) (hr : a⁻¹*b=s^i*δ*s^t)
    (n₀ n₁ : List AK3.RestartHistory.Move) :
    rowsGroup (leadingMiddle s a b n₀ n₁)≤gauge J (a*s^i) := by
  rw [←leadingMiddle_change_powers s a b i (-t) n₀ n₁]
  exact starts_inside J s (a*s^i) (b*s^(-t)) δ hs ht (reframe_double s δ a b i t hr) n₀ n₁

/-- Any finite chronological sequence of certified internal blocks preserves
the same subgroup, expressed in the current common conjugation frame. -/
inductive SafeTail (J : Subgroup G) : G → (G×G) → G → (G×G) → Prop
  | nil (a : G) (p : G×G) : SafeTail J a p a p
  | step {a z : G} {p q : G×G} (c d : G) (ns : List AK3.RestartHistory.Move)
      (ret : Returns J a c d p) (tail : SafeTail J (c*a) (basisRun ns (lastBlock p c d)) z q) :
      SafeTail J a p z q

theorem tail_inside {J : Subgroup G} {a b : G} {p q : G×G}
    (tail : SafeTail J a p b q) (inside : rowsGroup p≤gauge J a) :
    rowsGroup q≤gauge J b := by
  induction tail with
  | nil => exact inside
  | step c d ns ret _ ih => exact ih (keeps_inside J _ _ c d inside ret ns)

theorem tail_exclusion {J : Subgroup G} {a b : G} {p q : G×G}
    (tail : SafeTail J a p b q) (inside : rowsGroup p≤gauge J a)
    (c d z : G) (hz : z≠1) (sep : ∀ (e : ℤ), e≠0 → ∀ w : G, w*z^e*w⁻¹∉J)
    (ns : List AK3.RestartHistory.Move) :
    basisRun ns (lastBlock q c d)≠(1,z) :=
  excludes_inside J q b c d z hz (tail_inside tail inside) sep ns

theorem leading_three {J : Subgroup G} (s δ a b c d e f z : G) (i t : ℤ)
    (hs : s∈J) (ht : δ*s*δ⁻¹∈J) (hr : a⁻¹*b=s^i*δ*s^t) (hz : z≠1)
    (sep : ∀ (n : ℤ), n≠0 → ∀ w : G, w*z^n*w⁻¹∉J)
    (n₀ n₁ n₂ n₃ : List AK3.RestartHistory.Move)
    (ret : Returns J (a*s^i) c d (leadingMiddle s a b n₀ n₁)) :
    basisRun n₃ (lastBlock (basisRun n₂ (lastBlock (leadingMiddle s a b n₀ n₁) c d)) e f)≠(1,z) := by
  have h₁ := starts_inside_double J s δ a b i t hs ht hr n₀ n₁
  have h₂ := keeps_inside J _ _ c d h₁ ret n₂
  exact excludes_inside J _ _ e f z hz h₂ sep n₃

end
open Lean in
run_cmd do
  for d in [``reframe_double,``starts_inside_double,``tail_inside,``tail_exclusion,``leading_three] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.PhaseThree
