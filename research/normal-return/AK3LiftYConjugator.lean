import AK3LiftCubicCover

/-! The whole y-conjugator family modulo the normal closure of A². -/
namespace AK3.Lift.YConjugator

open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open SingleCorrection (dx)
open CubicCover (correction)

private def unit {p : ℕ} (a b : Power54.M p) (hab : a*b = 1 := by decide +kernel)
    (hba : b*a = 1 := by decide +kernel) : (Power54.M p)ˣ := ⟨a,b,hab,hba⟩

private def action {p : ℕ} (x y : (Power54.M p)ˣ) : F →* (Power54.M p)ˣ :=
  FreeGroup.lift fun i => if i = 0 then x else y

def at83 := action (unit !![0,82;1,19] !![19,1;82,0] (p := 83))
    (unit !![22,35;2,7] !![7,48;81,22])

/-- At the original (2,1,0) the middle goes to the identity in GL₂ itself. -/
theorem readings_210 :
    at83 (powerCandidate 6 * correction Y 2 1 0) = 1 ∧
    ((at83 dx)^2).val = -1 ∧ (at83 r).val.trace = 75 ∧ (at83 e).val.trace = 39 := by
  decide +kernel

-- Indices are the parities of the left and right exterior exponents.
private def probes : Fin 2 → Fin 2 → (p : ℕ) × (F →* (Power54.M p)ˣ) := ![
  ![⟨83, at83⟩, ⟨443, action (unit !![0,441;1,179] !![311,1;221,0])
    (unit !![358,227;1,211] !![211,216;442,358])⟩],
  ![⟨19, action (unit !![0,17;1,3] !![11,1;9,0])
    (unit !![7,2;1,14] !![14,17;18,7])⟩,
    ⟨751, action (unit !![0,750;1,33] !![33,1;750,0])
    (unit !![313,304;1,656] !![656,447;750,313])⟩]]

private abbrev Scalar {p : ℕ} (a : (Power54.M p)ˣ) :=
  a.val = Matrix.scalar (Fin 2) (a.val 0 0)

private theorem readings (b d : Fin 2) :
    let φ := (probes b d).2
    Scalar ((φ dx)^2) ∧ Scalar (φ (powerCandidate 6 * correction Y b.val 1 d.val)) ∧
      (φ r).val.trace ≠ (φ e).val.trace := by
  fin_cases b <;> fin_cases d <;> decide +kernel

private def parity (z : ℤ) : Fin 2 := ⟨(z%2).toNat,by omega⟩
private theorem parity_val (z : ℤ) : ((parity z).val : ℤ) = z%2 := Int.toNat_of_nonneg (by omega)

/-- One finite comparison, selected by exterior parity, suffices for an odd inner exponent. -/
def readsAsY (g : F) (i l : ℤ) : Prop :=
  let φ := (probes (parity i) (parity l)).2
  Commute ((φ Y)⁻¹ * φ g) (φ dx)

theorem of_reading (g : F) (i j l : ℤ) (hit : j%2 = 1 → readsAsY g i l) {c : F}
    (same : rowProjection (dx^(2 : ℕ)) c = rowProjection (dx^(2 : ℕ)) (correction g i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  let π := rowProjection (dx^(2 : ℕ))
  have per : (π dx)^2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have reduce (z : ℤ) : (π dx)^z = (π dx)^(z%2) := zpow_eq_zpow_emod' z per
  change π c = π (correction g i j l) at same
  by_cases even : j%2 = 0
  · have value : π c = π (dx^(i+l)) := by
      rw [same]
      simp only [correction,map_mul,map_zpow,map_inv,reduce j,even,zpow_zero,mul_one,mul_inv_cancel,zpow_add]
    have mem : c / dx^(i+l) ∈ rowNormal (dx^(2 : ℕ)) := (QuotientGroup.eq_one_iff _).mp (by
      change π (c / dx^(i+l)) = 1
      rw [map_div,div_eq_one]
      exact value)
    simpa using OuterPowers.square_corrections 0 (i+l) mem
  · let b := parity i
    let d := parity l
    obtain ⟨period,base,apart⟩ := readings b d
    let φ := (probes b d).2
    have comm : Commute ((φ Y)⁻¹ * φ g) (φ dx) := hit (by omega)
    have conj : φ g * φ dx * (φ g)⁻¹ = φ Y * φ dx * (φ Y)⁻¹ := by
      calc
        _ = φ Y * (((φ Y)⁻¹ * φ g) * φ dx) * (φ g)⁻¹ := by group
        _ = _ := by rw [comm.eq]; group
    have mid : φ (powerCandidate 6 * correction g b.val 1 d.val) =
        φ (powerCandidate 6 * correction Y b.val 1 d.val) := by
      simp only [correction,map_mul,map_zpow,map_inv,zpow_one,conj]
    apply CubicCover.of_central_action φ 6 (m := 2) (CubicCover.correction_mem g b.val 1 d.val)
      (Power54.central_of_scalar period) (mid ▸ Power54.central_of_scalar base)
      (fun h => apart (Power48.trace_of_conjugate h))
    change π c = π (correction g b.val 1 d.val)
    rw [same]
    simp only [correction,map_mul,map_inv,map_zpow,reduce i,reduce j,reduce l,parity_val,b,d,
      show j%2 = 1 by omega]

/-- Arbitrary exponents and arbitrary insertions of conjugates of A² or A⁻². -/
theorem all_mod_two (i j l : ℤ) {c : F}
    (same : rowProjection (dx^(2 : ℕ)) c = rowProjection (dx^(2 : ℕ)) (correction Y i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e :=
  of_reading Y i j l (fun _ => by simp [readsAsY,Commute]) same

private def periods : Fin 2 → Fin 2 → ℕ := ![![41,221],![19,375]]

def conjugatorPeriod (i l : ℤ) : ℕ := periods (parity i) (parity l)

private theorem commutes_at_period (b d : Fin 2) :
    let φ := (probes b d).2
    Commute ((φ Y)^(periods b d)) (φ dx) := by
  unfold Commute SemiconjBy
  fin_cases b <;> fin_cases d <;> decide +kernel

/-- For a fixed exterior pair the conjugator may run over an infinite progression. -/
theorem y_powers (t i j l : ℤ) {c : F}
    (same : rowProjection (dx^(2 : ℕ)) c = rowProjection (dx^(2 : ℕ))
      (correction (Y^((conjugatorPeriod i l : ℤ)*t+1)) i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  apply of_reading _ i j l _ same
  intro _
  dsimp only [readsAsY,conjugatorPeriod]
  rw [map_zpow,add_comm (_*t),zpow_add,zpow_one,zpow_mul,zpow_natCast,inv_mul_cancel_left]
  exact (commutes_at_period (parity i) (parity l)).zpow_left t

theorem all_exponents (i j l : ℤ) :
    let u := powerCandidate 6 * correction Y i j l
    Block r f u ∧ ¬ Block u r e := all_mod_two i j l rfl

/-- The conjugator itself may vary in the double coset modulo A². -/
theorem conjugator_class (g : F) (a b : ℤ)
    (hg : rowProjection (dx^(2 : ℕ)) g = rowProjection (dx^(2 : ℕ)) (dx^a * Y * dx^b))
    (i j l : ℤ) {c : F}
    (same : rowProjection (dx^(2 : ℕ)) c = rowProjection (dx^(2 : ℕ)) (correction g i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  apply all_mod_two (i+a) j (l-a)
  rw [same]
  simp only [correction,map_mul,map_inv,map_zpow,hg,zpow_add,zpow_sub]
  group

/-- This action kills both the selected middle word and A³. -/
def at13 : F →* Equiv.Perm (Fin 13) := FreeGroup.lift fun i =>
  if i = 0 then [1,2,5,4,7,8,3,9,12].formPerm * [6,10].formPerm
  else [0,1,2,3,4].formPerm * [5,6,7,8,9].formPerm * [10,11,12].formPerm

theorem cubic_readings :
    (at13 dx)^3 = 1 ∧ at13 (powerCandidate 6 * correction Y 2 1 0) = 1 ∧
    (at13 r)^8 = 1 ∧ (at13 e)^8 ≠ 1 ∧ (at13 Y)^15 = 1 := by decide +kernel

/-- Every lift of the (2,1,0) residue triple modulo A³ is excluded, even
if y is replaced by any conjugator with the same permutation on thirteen points. -/
theorem target_mod_three (g : F) (hg : at13 g = at13 Y) (i j l : ℤ)
    (hi : i%3 = 2) (hj : j%3 = 1) (hl : l%3 = 0) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction g i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  obtain ⟨per,base,hr,he,_⟩ := cubic_readings
  apply CubicCover.of_separating_action at13 6 (CubicCover.correction_mem g i j l) per _
    (fun h => he (isConj_one_right.mp (hr ▸ h.pow 8))) same
  have reduce (z a : ℤ) (h : z%3 = a) : (at13 dx)^z = (at13 dx)^a :=
    (zpow_eq_zpow_emod' z per).trans (congrArg (fun n : ℤ => (at13 dx)^n) h)
  simp only [correction,map_mul,map_inv,map_zpow] at base ⊢
  rwa [hg,reduce i 2 hi,reduce j 1 hj,reduce l 0 hl]

theorem cubic_y_powers (t i j l : ℤ) (hi : i%3 = 2) (hj : j%3 = 1) (hl : l%3 = 0) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction (Y^(15*t+1)) i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  apply target_mod_three _ _ i j l hi hj hl same
  rw [map_zpow,zpow_add,zpow_mul,zpow_one]
  change ((at13 Y)^(15 : ℕ))^t * at13 Y = at13 Y
  rw [cubic_readings.2.2.2.2,one_zpow,one_mul]

private theorem cubic_matrix {p : ℕ} (φ : F →* (Power54.M p)ˣ) {i l : ℤ} {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y i 1 l))
    (valid : Scalar ((φ dx)^3) ∧ Scalar (φ (powerCandidate 6 * correction Y i 1 l)) ∧
      (φ r).val.trace ≠ (φ e).val.trace) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e :=
  CubicCover.of_central_action φ 6 (CubicCover.correction_mem Y i 1 l)
    (Power54.central_of_scalar valid.1) (Power54.central_of_scalar valid.2.1)
    (fun h => valid.2.2 (Power48.trace_of_conjugate h)) same

private def at7 : F →* Equiv.Perm (Fin 7) := FreeGroup.lift fun i =>
  if i = 0 then [1,4,2,6,3,5].formPerm else [0,1,2,3,4,5,6].formPerm

private theorem cubic_rows (b d : Fin 3) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y b.val 1 d.val)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  fin_cases b <;> fin_cases d
  · exact cubic_matrix (action (p := 127) (unit !![0,126;1,4] !![4,1;126,0])
      (unit !![83,44;1,100] !![100,83;126,83])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 19) (unit !![0,18;1,7] !![7,1;18,0])
      (unit !![0,9;2,2] !![2,10;17,0])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 797) (unit !![0,795;1,244] !![122,1;398,0])
      (unit !![80,379;2,139] !![139,418;795,80])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 17) (unit !![0,16;1,8] !![8,1;16,0])
      (unit !![14,3;3,8] !![8,14;14,14])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 11) (unit !![0,9;1,4] !![2,1;5,0])
      (unit !![9,2;1,4] !![4,9;10,9])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 31) (unit !![0,28;1,2] !![11,1;10,0])
      (unit !![27,16;2,15] !![15,15;29,27])) same (by decide +kernel)
  · exact target_mod_three Y rfl 2 1 0 rfl rfl rfl same
  · have h : (at7 dx)^3 = 1 ∧ at7 (powerCandidate 6 * correction Y 2 1 1) = 1 ∧
        (at7 r)^10 = 1 ∧ (at7 e)^10 ≠ 1 := by decide +kernel
    exact CubicCover.of_separating_action at7 6 (CubicCover.correction_mem Y 2 1 1) h.1 h.2.1
      (fun conj => h.2.2.2 (isConj_one_right.mp (h.2.2.1 ▸ conj.pow 10))) same
  · exact cubic_matrix (action (p := 53) (unit !![0,51;1,13] !![33,1;26,0])
      (unit !![20,6;1,3] !![3,47;52,20])) same (by decide +kernel)

/-- For every interior exponent congruent to one, cubic insertions work for all exterior pairs. -/
theorem one_mod_three (i j l : ℤ) (hj : j%3 = 1) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  let π := rowProjection (dx^(3 : ℕ))
  have per : (π dx)^3 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  let digit (z : ℤ) : Fin 3 := ⟨(z%3).toNat,by omega⟩
  have digit_val (z : ℤ) : ((digit z).val : ℤ) = z%3 := Int.toNat_of_nonneg (by omega)
  have reduce (z : ℤ) : (π dx)^z = (π dx)^(z%3) := zpow_eq_zpow_emod' z per
  apply cubic_rows (digit i) (digit l)
  rw [same]
  change π (correction Y i j l) = π (correction Y (digit i).val 1 (digit l).val)
  simp only [correction,map_mul,map_zpow,map_inv,digit_val,
    reduce i,reduce j,reduce l,hj]

open Lean in
run_cmd do
  for n in [``readings_210,``of_reading,``all_mod_two,``y_powers,``all_exponents,``conjugator_class,
      ``cubic_readings,``target_mod_three,``cubic_y_powers,``one_mod_three] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.YConjugator
