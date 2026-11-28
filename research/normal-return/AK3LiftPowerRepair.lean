import AK3LiftDeepReturn

/-! A scoped obstruction for *all* integer powers of the depth word used as
second-row conjugator. The prefix may be any list attaining the given near exit. -/
namespace AK3.Lift.DeepReturn
open AK3.SSeven Verify.AtomicSemantics
open scoped commutatorElement
set_option maxRecDepth 12000

/-- In this second action on five points X acts by -t, rather than 2t. -/
def ten : F →* DihedralGroup 5 := FreeGroup.lift
  (fun i => if i=0 then DihedralGroup.sr 0 else DihedralGroup.r 1)

theorem ten_depthWord (n : ℕ) :
    ten (depthWord n) = DihedralGroup.r 2 ∨ ten (depthWord n) = DihedralGroup.r 3 := by
  induction n with
  | zero => left; decide +kernel
  | succ n ih =>
    have next : ten (depthWord (n+1)) = ⁅(ten liftX)⁻¹,(ten (depthWord n))^3⁆ := by
      rw [depthWord,map_commutatorElement,map_inv,map_pow]
    rw [next]
    rcases ih with h|h
    · right; rw [h]; decide +kernel
    · left; rw [h]; decide +kernel

def afterPower (n : ℕ) (h : ℤ) := (depthWord n)^h * (e * depthWord n) * ((depthWord n)^h)⁻¹

private theorem mod_five_power {G : Type*} [Group G] (g : G) (hg : g^5=1) (h : ℤ) :
    g^h = g^(h%5) := by
  calc
    g^h = g^(h%5 + 5*(h/5)) := by rw [Int.emod_add_mul_ediv]
    _ = g^(h%5) := by rw [zpow_add,zpow_mul]; simp [hg]

private theorem test_mod_five {G : Type*} [Group G] (φ : F →* G) {n : ℕ} {g : G}
    (hk : φ (depthWord n) = g) (hg : g^5=1) (h : ℤ) :
    φ (afterPower n h) = g^(h%5) * (φ e * g) * (g^(h%5))⁻¹ := by
  simp only [afterPower,map_mul,map_inv,map_zpow,hk,mod_five_power g hg h]

private theorem five_checks (j : Fin 5) :
    ((five Y)^(j.val : ℤ) * (five e * five Y) * ((five Y)^(j.val : ℤ))⁻¹ = five e) ↔
    j.val = 2 := by fin_cases j <;> decide +kernel

private theorem ten_checks (j : Fin 5) (g : DihedralGroup 5)
    (hg : g = .r 2 ∨ g = .r 3) :
    (g^(j.val : ℤ) * (ten e * g) * (g^(j.val : ℤ))⁻¹ = ten e) ↔ j.val = 3 := by
  rcases hg with rfl|rfl <;> fin_cases j <;> decide +kernel

theorem power_congruences (n : ℕ) (h : ℤ) :
    (five (afterPower n h) = five e ↔ h%5=2) ∧
    (ten (afterPower n h) = ten e ↔ h%5=3) := by
  let j : Fin 5 := ⟨(h%5).toNat, by omega⟩
  have hj : (j.val : ℤ) = h%5 := by dsimp [j]; omega
  have ht := ten_depthWord n
  have period : (ten (depthWord n))^5 = 1 := by
    rcases ht with h|h <;> rw [h] <;> decide +kernel
  constructor
  · rw [test_mod_five five (five_depthWord n) (by decide +kernel) h, ← hj,
        five_checks]
    omega
  · rw [test_mod_five ten (g := ten (depthWord n)) rfl period h, ← hj, ten_checks j _ ht]
    omega

/-- No power-repaired prefix followed by the prescribed 62 moves reaches the
fixed endpoint even in the product of the two explicit finite images. -/
theorem no_power_repair (n : ℕ) (h : ℤ) (pre : List Move)
    (hp : evalState (wordRun pre Endpoints.start) = (f,afterPower n h)) :
    project (five.prod ten) (evalState (wordRun (pre ++ backwardMoves) Endpoints.start)) ≠
      project (five.prod ten) (evalState inputPair) := by
  intro hit
  rw [raw_append, ← backward_exact] at hit
  have same := image_suffix_injective _ (five.prod ten) backwardMoves _ _ hit
  rw [hp] at same
  have rows : (five (afterPower n h), ten (afterPower n h)) = (five e,ten e) :=
    congrArg Prod.snd same
  have h₁ := (power_congruences n h).1.mp (congrArg Prod.fst rows)
  have h₂ := (power_congruences n h).2.mp (congrArg Prod.snd rows)
  omega

/-- Every member of the tested family is a genuine free-group move prefix. -/
theorem power_prefix_exists (n : ℕ) (h : ℤ) :
    ∃ pre : List Move, evalState (wordRun pre Endpoints.start) = (f,afterPower n h) := by
  obtain ⟨ms,hm⟩ := finite_depth_exit n
  obtain ⟨adj,ha⟩ := Class31Map.conj_second ((depthWord n)^h) f (e*depthWord n)
  exact ⟨ms ++ adj, by rw [raw_append,eval_wordRun,hm]; exact ha⟩

/-- Using a conjugate of the depth word allows different effective powers
in the two five-point images. This word still belongs to the same layer. -/
def mixed (n : ℕ) := (depthWord n)^(-14 : ℤ) * (X * depthWord n * X⁻¹)^3

private theorem eval_mixed {G : Type*} [Group G] (φ : F →* G) (n : ℕ)
    (v : G) (hv : φ (depthWord n) = v) :
    φ (mixed n) = v^(-14 : ℤ) * (φ X * v * (φ X)⁻¹)^3 := by
  simp only [mixed,map_zpow,map_pow,map_mul,map_inv,hv]

def threeTests := (seven.prod five).prod ten

/-- Exact second-row image of the mixed correction immediately before the 62-move suffix. -/
theorem mixed_exit_image (n : ℕ) :
    ((π n).prod threeTests) (mixed n * (e * depthWord n) * (mixed n)⁻¹) =
    ((π n).prod threeTests) e := by
  let k := depthWord n
  let g := mixed n
  have hz : π n k = 1 := (QuotientGroup.eq_one_iff _).mpr (depthWord_mem n)
  have hg : π n g = 1 := by simp [g,eval_mixed _ n 1 hz]
  have atDepth : π n (g*(e*k)*g⁻¹) = π n e := by simp [hg,hz]
  have hs : seven (g*(e*k)*g⁻¹) = seven e := by
    simp only [map_mul,map_inv,g,k,eval_mixed _ _ _ (seven_depthWord n),seven_depthWord]
    decide +kernel
  have hf : five (g*(e*k)*g⁻¹) = five e := by
    simp only [map_mul,map_inv,g,k,eval_mixed _ _ _ (five_depthWord n),five_depthWord]
    decide +kernel
  have ht : ten (g*(e*k)*g⁻¹) = ten e := by
    rcases ten_depthWord n with h|h <;>
      simp only [map_mul,map_inv,g,k,eval_mixed _ _ _ h,h] <;> decide +kernel
  exact Prod.ext atDepth (Prod.ext (Prod.ext hs hf) ht)

/-- Escape from the power-only obstruction, at every chosen depth, on a single
official move list. The common quotient and all class-n nilpotent tests factor
through π n by the preceding module. -/
theorem mixed_endpoint (n : ℕ) :
    ∃ ms : List Move, project ((π n).prod threeTests) (evalState (wordRun ms Endpoints.start)) =
      project ((π n).prod threeTests) (evalState inputPair) := by
  let k := depthWord n
  let g := mixed n
  obtain ⟨pre,hpre⟩ := finite_depth_exit n
  obtain ⟨fix,hfix⟩ := Class31Map.conj_second g f (e*k)
  have here : evalState (wordRun (pre ++ fix) Endpoints.start) = (f,g*(e*k)*g⁻¹) := by
    rw [raw_append,eval_wordRun,hpre]; exact hfix
  let φ := (π n).prod threeTests
  have near : project φ (evalState (wordRun (pre ++ fix) Endpoints.start)) =
      project φ (evalState targetPair) := by
    rw [here]
    exact Prod.ext rfl (mixed_exit_image n)
  refine ⟨(pre ++ fix) ++ backwardMoves, ?_⟩
  rw [raw_append,project_wordRun,near,← project_wordRun,backward_exact]

open Lean in
run_cmd do
  for n in [``power_congruences, ``no_power_repair, ``power_prefix_exists, ``mixed_endpoint] do
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"

end AK3.Lift.DeepReturn
