import AK3LiftMovingAffine
import AK3LiftPower18900

/-! Two-color affine permutation certificates for both first surviving powers. -/
namespace AK3.Lift.Recolor
open AK3.Lift.DeepReturn AK3.Lift.RowBlocks AK3.Lift.MiddleWord AK3.SSeven.Endpoint

abbrev Point (p : ℕ) := Fin p × Bool

/-- Bit t of mask prescribes a swap on the forward generator edge out of t. -/
def generator {p : ℕ} [NeZero p] (a ai d : Fin p) (unit : ai*a = 1) (mask : ℕ) :
    Equiv.Perm (Point p) where
  toFun z := (a*z.1+d, xor z.2 (mask.testBit z.1.val))
  invFun z := (ai*(z.1-d), xor z.2 (mask.testBit (ai*(z.1-d)).val))
  left_inv := by
    rintro ⟨t,c⟩
    simp [← mul_assoc,unit]
  right_inv := by
    rintro ⟨t,c⟩
    simp [← mul_assoc,mul_comm a ai,unit]

private def probe {p : ℕ} (x y : Equiv.Perm (Point p)) : F →* Equiv.Perm (Point p) :=
  FreeGroup.lift fun i => if i = 0 then x else y

def positive := probe (p := 107) (generator 22 73 0 (by decide) 0x7292fcb214d854eaf5f62dcf014)
  (generator 23 14 1 (by decide) 0)

def negative := probe (p := 47) (generator 37 14 0 (by decide) 0xc33e83c1b70)
  (generator 24 2 1 (by decide) 0)

def small := probe (p := 23) (generator 21 11 0 (by decide) 0)
  (generator 21 11 1 (by decide) 0x48334e)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

theorem positive_fixed :
    positive r (66,false) = (66,false) ∧ (∀ z, positive e z ≠ z) := by decide +kernel

theorem negative_fixed :
    (∀ z, negative r z ≠ z) ∧ negative e (27,false) = (27,false) := by decide +kernel

theorem small_images :
    small (powerCandidate 1) = 1 ∧ (∀ z, small r z ≠ z) ∧ small e (1,false) = (1,false) := by
  decide +kernel

private theorem double_power {G : Type*} [Group G] (g : G) (n : ℕ) (v w : G)
    (hn : g^n = v) (sq : v*v = w) : g^(n+n) = w := by rw [pow_add,hn,sq]

theorem negative_powers : (negative r)^46 = 1 ∧ negative f*(negative r)^16 = 1 := by
  let g := negative r
  let v1 := (generator (p := 47) 37 14 42 (by decide) 0x43523d45330b)
  have h1 : g = v1 := by decide +kernel
  let v2 := (generator (p := 47) 6 8 45 (by decide) 0x40b07fcbac47)
  have h2 : g^2 = v2 := double_power g 1 v1 v2 (by simpa only [pow_one] using h1) (by decide +kernel)
  let v4 := (generator (p := 47) 36 17 33 (by decide) 0x14a122b8917b)
  have h4 : g^4 = v4 := double_power g 2 v2 v4 h2 (by decide +kernel)
  let v8 := (generator (p := 47) 27 7 46 (by decide) 0x66a1e704c8d3)
  have h8 : g^8 = v8 := double_power g 4 v4 v8 h4 (by decide +kernel)
  let v16 := (generator (p := 47) 24 2 19 (by decide) 0x4d1d47489254)
  have h16 : g^16 = v16 := double_power g 8 v8 v16 h8 (by decide +kernel)
  let v32 := (generator (p := 47) 12 4 5 (by decide) 0x99a0b2ae697)
  have h32 : g^32 = v32 := double_power g 16 v16 v32 h16 (by decide +kernel)
  constructor
  · change g^46 = 1
    rw [show 46 = 2+4+8+32 by decide,pow_add,pow_add,pow_add,h2,h4,h8,h32]
    decide +kernel
  · change negative f*g^16 = 1
    rw [h16]
    decide +kernel

theorem positive_powers : (positive r)^212 = 1 ∧ positive f*(positive r)^164 = 1 := by
  let g := positive r
  let v1 := (generator (p := 107) 22 73 5 (by decide) 0x2e8ab3c4d63c4fd9d6c3f507805)
  have h1 : g = v1 := by decide +kernel
  let v2 := (generator (p := 107) 56 86 8 (by decide) 0x23179675088265bd65630daad97)
  have h2 : g^2 = v2 := double_power g 1 v1 v2 (by simpa only [pow_one] using h1) (by decide +kernel)
  let v4 := (generator (p := 107) 33 13 28 (by decide) 0x3c09d7605f31393e5fb2ae398d2)
  have h4 : g^4 = v4 := double_power g 2 v2 v4 h2 (by decide +kernel)
  let v8 := (generator (p := 107) 19 62 96 (by decide) 0x4dc453e2d218ca00881c9722632)
  have h8 : g^8 = v8 := double_power g 4 v4 v8 h4 (by decide +kernel)
  let v16 := (generator (p := 107) 40 99 101 (by decide) 0x31a831ca92919ae085724740056)
  have h16 : g^16 = v16 := double_power g 8 v8 v16 h8 (by decide +kernel)
  let v32 := (generator (p := 107) 102 64 75 (by decide) 0x3913b0310b9da7a6e60c338b94)
  have h32 : g^32 = v32 := double_power g 16 v16 v32 h16 (by decide +kernel)
  let v64 := (generator (p := 107) 25 30 21 (by decide) 0x2717cb80d9a86aac5bcb4df93e8)
  have h64 : g^64 = v64 := double_power g 32 v32 v64 h32 (by decide +kernel)
  let v128 := (generator (p := 107) 90 44 11 (by decide) 0x39aa4d03d239c761ec1708416c6)
  have h128 : g^128 = v128 := double_power g 64 v64 v128 h64 (by decide +kernel)
  constructor
  · change g^212 = 1
    rw [show 212 = 4+16+64+128 by decide,pow_add,pow_add,pow_add,h4,h16,h64,h128]
    decide +kernel
  · change positive f*g^164 = 1
    rw [show 164 = 4+32+128 by decide,pow_add,pow_add,h4,h32,h128]
    decide +kernel

private theorem killed_at {G : Type*} [Group G] (φ : F →* G) {m j : ℕ} {k : ℤ}
    (period : (φ r)^m = 1) (zero : φ f*(φ r)^j = 1) (hk : k%m = j) :
    φ (powerCandidate k) = 1 := by
  rw [powerCandidate,map_mul,map_zpow,zpow_eq_zpow_emod' k period,hk,zpow_natCast]
  exact zero

theorem positive_killed {k : ℤ} (hk : k%212 = 164) : positive (powerCandidate k) = 1 :=
  killed_at positive positive_powers.1 positive_powers.2 hk

theorem negative_killed {k : ℤ} (hk : k%46 = 16) : negative (powerCandidate k) = 1 :=
  killed_at negative negative_powers.1 negative_powers.2 hk

/-- Both readings can be made at the same colored point. The short frames take
coordinate zero to the respective unique fixed coordinates. -/
theorem origin_readings :
    let readAt (φ : F →* Equiv.Perm (Point 107)) (g w : F) := φ (g⁻¹*w*g) (0,false)
    let readAtNeg (g w : F) := negative (g⁻¹*w*g) (0,false)
    readAt positive (X⁻¹*Y⁻¹*X*Y⁻¹) r = (0,false) ∧
    readAt positive (Y^4) e = (0,true) ∧
    readAtNeg (Y⁻¹*X*Y⁻¹) r = (0,true) ∧
    readAtNeg ((Y^2)⁻¹*X*Y⁻¹) e = (0,false) := by decide +kernel

theorem excluded {k : ℤ} (hk : k%212 = 164 ∨ k%46 = 16) : ¬ Block (powerCandidate k) r e := by
  intro block
  have conj := (right_iff_conj (power_left k)).mp ((block_iff_matches ..).mp block)
  rcases hk with h|h
  · exact Power22.nonconjugate_of_fixed positive_fixed.2 positive_fixed.1
      (conj_in_image positive (positive_killed h) conj).symm
  · exact Power22.nonconjugate_of_fixed negative_fixed.1 negative_fixed.2
      (conj_in_image negative (negative_killed h) conj)

theorem interval_excluded {k : ℤ} (lo : -367567200 < k) (hi : k < 367567200) :
    ¬ Block (powerCandidate k) r e := by
  intro block
  obtain ⟨nz,divides⟩ := Power18900.necessary block
  have choices : k = 183783600 ∨ k = -183783600 := by omega
  rcases choices with h|h <;> subst k <;> exact excluded (by decide) block

open Verify.AtomicSemantics in
/-- For every finite list of official moves, if the first word equals f*r^k
after each prefix, the second word cannot go from r to e in this interval. -/
theorem fixed_first_no_exit {k : ℤ} (hk : |k| < 367567200)
    (ms : List Move) (fixed : ∀ i ≤ ms.length,
      (groupRun (ms.take i) (powerCandidate k,r)).1 = powerCandidate k) :
    (groupRun ms (powerCandidate k,r)).2 ≠ e := by
  intro hit
  have block := block_of_fixed_first_run ms (powerCandidate k) r fixed
  rw [hit] at block
  exact interval_excluded (abs_lt.mp hk).1 (abs_lt.mp hk).2 block

open Verify.AtomicSemantics in
/-- The same statement for the word interpreter, from any word representatives
of the starting pair. -/
theorem fixed_first_wordRun_no_exit {k : ℤ} (hk : |k| < 367567200)
    (ms : List Move) (s : WordState) (start : evalState s = (powerCandidate k,r))
    (fixed : ∀ i ≤ ms.length, (evalState (wordRun (ms.take i) s)).1 = powerCandidate k) :
    (evalState (wordRun ms s)).2 ≠ e := by
  simp only [eval_wordRun,start] at fixed ⊢
  exact fixed_first_no_exit hk ms fixed

theorem interval_for_row_words {w : F} (left : Block r f (RowWords.fromRows w))
    (lo : -367567200 < ey w) (hi : ey w < 367567200) : ¬ Block (RowWords.fromRows w) r e := by
  intro right
  have power := RowWords.reduces_to_power left right
  rcases (RowWords.left_iff w).mp left with h|h <;> rw [h] at power
  all_goals exact interval_excluded (by omega) (by omega) power

open Lean in
run_cmd do
  for name in [``positive_killed, ``negative_killed, ``small_images, ``origin_readings,
      ``excluded, ``interval_excluded, ``fixed_first_no_exit, ``fixed_first_wordRun_no_exit, ``interval_for_row_words] do
    let axs ← Lean.collectAxioms name
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axs}"
    logInfo m!"{name}: {axs}"

end AK3.Lift.Recolor
