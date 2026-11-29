import AK3LiftCubicCover

/-! The y-conjugator family modulo A² and the cubic insertion tests for 26 residue classes. -/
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

private theorem cubic_matrix {p : ℕ} (φ : F →* (Power54.M p)ˣ) {i j l : ℤ} {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y i j l))
    (valid : Scalar ((φ dx)^3) ∧ Scalar (φ (powerCandidate 6 * correction Y i j l)) ∧
      (φ r).val.trace ≠ (φ e).val.trace) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e :=
  CubicCover.of_central_action φ 6 (CubicCover.correction_mem Y i j l)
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

private def cubicDigit (z : ℤ) : Fin 3 := ⟨(z%3).toNat,by omega⟩

private theorem cubicDigit_val (z : ℤ) : ((cubicDigit z).val : ℤ) = z%3 :=
  Int.toNat_of_nonneg (by omega)

private theorem cubic_reduce (z : ℤ) :
    ((rowProjection (dx^(3 : ℕ))) dx)^z = ((rowProjection (dx^(3 : ℕ))) dx)^(z%3) := by
  apply zpow_eq_zpow_emod'
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

private theorem cubic_digits (i j l k : ℤ) (hj : j%3 = k) :
    rowProjection (dx^(3 : ℕ)) (correction Y i j l) =
    rowProjection (dx^(3 : ℕ)) (correction Y (cubicDigit i).val k (cubicDigit l).val) := by
  simp only [correction,map_mul,map_zpow,map_inv,cubicDigit_val,
    cubic_reduce i,cubic_reduce j,cubic_reduce l,hj]

/-- For every interior exponent congruent to one, cubic insertions work for all exterior pairs. -/
theorem one_mod_three (i j l : ℤ) (hj : j%3 = 1) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e :=
  cubic_rows (cubicDigit i) (cubicDigit l) (same.trans (cubic_digits i j l 1 hj))

/-- The lift on twelve base points used for (1,2,0). -/
private abbrev Sheet := Fin 12 × ZMod 137

private def at1644 : F →* Equiv.Perm Sheet := FreeGroup.lift fun i =>
  if i = 0 then CubicCover.lift
    ([0,4,10,9].formPerm * [1,5].formPerm * [2,8,11,6].formPerm * [3,7].formPerm)
    ![43,126,24,81,3,121,135,88,78,69,24,45]
  else CubicCover.lift
    ([0,1,2,3].formPerm * [4,5,6,7].formPerm * [8,9].formPerm * [10,11].formPerm)
    ![96,106,23,118,110,83,1,71,25,29,21,92]

private def shift (z : ZMod 137) : Equiv.Perm Sheet :=
  CubicCover.lift 1 (fun _ => z)

private theorem commutes_shift (w : F) (z : ZMod 137) : Commute (at1644 w) (shift z) := by
  have gen (σ : Equiv.Perm (Fin 12)) (b : Fin 12 → ZMod 137) :
      Commute (CubicCover.lift σ b) (shift z) := by
    change CubicCover.lift σ b * CubicCover.lift 1 _ = CubicCover.lift 1 _ * CubicCover.lift σ b
    simp only [CubicCover.lift_mul,mul_one,one_mul,Equiv.Perm.one_apply,add_comm z]
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | of i => fin_cases i <;> apply gen
  | inv_of i h => rw [map_inv]; exact h.inv_left
  | mul u v hu hv => rw [map_mul]; exact hu.mul_left hv

private theorem fixed_sheet (w : F) (i : Fin 12) (z : ZMod 137) :
    at1644 w (i,z) = (i,z) ↔ at1644 w (i,0) = (i,0) := by
  have point : shift z (i,0) = (i,z) := by change (i,0+z) = (i,z); rw [zero_add]
  have eq := congrArg (fun s : Equiv.Perm Sheet => s (i,0)) (commutes_shift w z).eq
  change at1644 w (shift z (i,0)) = shift z (at1644 w (i,0)) at eq
  rw [← point,eq]
  exact (shift z).injective.eq_iff

set_option maxRecDepth 24000 in
private theorem sheet_readings :
    (∀ i : Fin 12, at1644 (dx^3) (i,0) = (i,0)) ∧
    (∀ i : Fin 12, at1644 (powerCandidate 6 * correction Y 1 2 0) (i,0) = (i,0)) ∧
    at1644 (r^2) (4,0) = (4,0) ∧ (∀ i : Fin 12, at1644 (e^2) (i,0) ≠ (i,0)) := by
  decide +kernel

private theorem fixed_of_conjugate {P : Type*} {σ τ : Equiv.Perm P} (conj : IsConj σ τ)
    {p : P} (fixed : σ p = p) : ∃ q, τ q = q := by
  obtain ⟨s,hs⟩ := isConj_iff.mp conj
  refine ⟨s p,?_⟩
  rw [← hs]
  change s (σ (s.symm (s p))) = s p
  rw [s.symm_apply_apply,fixed]

set_option maxRecDepth 24000 in
private theorem sheet_row {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y 1 2 0)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  obtain ⟨ha,hu,hr,he⟩ := sheet_readings
  have one (w : F) (h : ∀ i : Fin 12, at1644 w (i,0) = (i,0)) : at1644 w = 1 := by
    ext ⟨i,z⟩ : 1
    exact (fixed_sheet w i z).mpr (h i)
  apply CubicCover.of_separating_action at1644 6 (CubicCover.correction_mem Y 1 2 0)
    (by simpa only [map_pow] using one _ ha) (one _ hu) _ same
  intro conj
  have h : IsConj (at1644 (r^2)) (at1644 (e^2)) := by simpa only [map_pow] using conj.pow 2
  obtain ⟨⟨i,z⟩,fix⟩ := fixed_of_conjugate h hr
  exact he i ((fixed_sheet (e^2) i z).mp fix)

private theorem second_rows (b d : Fin 3) (covered : b ≠ 0 ∨ d ≠ 1) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y b.val 2 d.val)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  fin_cases b <;> fin_cases d
  · exact cubic_matrix (action (p := 23) (unit !![0,22;1,9] !![9,1;22,0])
      (unit !![7,5;3,22] !![22,18;20,7])) same (by decide +kernel)
  · simp at covered
  · exact cubic_matrix (action (p := 919) (unit !![0,916;1,283] !![707,1;306,0])
      (unit !![263,256;1,906] !![906,663;918,263])) same (by decide +kernel)
  · exact sheet_row same
  · exact cubic_matrix (action (p := 173) (unit !![0,171;1,3] !![88,1;86,0])
      (unit !![125,141;1,134] !![134,32;172,125])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 113) (unit !![0,112;1,53] !![53,1;112,0])
      (unit !![53,85;4,64] !![64,28;109,53])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 31) (unit !![0,28;1,12] !![4,1;10,0])
      (unit !![4,21;5,11] !![11,10;26,4])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 19) (unit !![0,18;1,5] !![5,1;18,0])
      (unit !![0,18;1,8] !![8,1;18,0])) same (by decide +kernel)
  · exact cubic_matrix (action (p := 163) (unit !![0,161;1,26] !![13,1;81,0])
      (unit !![47,98;3,145] !![145,65;160,47])) same (by decide +kernel)

/-- Eight of the nine exterior pairs at inner residue two allow unrestricted cubic insertions. -/
theorem two_mod_three (i j l : ℤ) (hj : j%3 = 2) (covered : i%3 ≠ 0 ∨ l%3 ≠ 1) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y i j l)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  apply second_rows (cubicDigit i) (cubicDigit l) _ (same.trans (cubic_digits i j l 2 hj))
  rcases covered with h | h
  · left; intro e; apply h; rw [← cubicDigit_val i,e]; rfl
  · right; intro e; apply h; rw [← cubicDigit_val l,e]; rfl

/-- Any remaining second block among the twenty-seven cubic classes lies in (0,2,1). -/
theorem necessary_cubic_class (i j l : ℤ) {c : F}
    (same : rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) (correction Y i j l))
    (right : Block (powerCandidate 6 * c) r e) : i%3 = 0 ∧ j%3 = 2 ∧ l%3 = 1 := by
  have nonzero : j%3 ≠ 0 := by
    intro hj
    let π := rowProjection (dx^(3 : ℕ))
    have v : π c = π (dx^(i+l)) := by
      rw [same]
      simp only [π,correction,map_mul,map_inv,map_zpow,cubic_reduce j,hj,zpow_zero,
        mul_one,mul_inv_cancel,zpow_add]
    have mem : c / dx^(i+l) ∈ rowNormal (dx^(3 : ℕ)) := (QuotientGroup.eq_one_iff _).mp (by
      change π (c / dx^(i+l)) = 1
      rw [map_div,div_eq_one]
      exact v)
    exact (by simpa using (OuterPowers.cube_corrections 0 (i+l) mem).2 :
      ¬ Block (powerCandidate 6 * c) r e) right
  have notone : j%3 ≠ 1 := fun h => (one_mod_three i j l h same).2 right
  have hj : j%3 = 2 := by omega
  have h : ¬ (i%3 ≠ 0 ∨ l%3 ≠ 1) := fun bad => (two_mod_three i j l hj bad same).2 right
  grind

/-- A list of transported insertions (h,k) represents the factors h A^(3k) h⁻¹
on the right of the starting correction. -/
def cubeProduct (insertions : List (F × ℤ)) : F :=
  (insertions.map fun ⟨h,k⟩ => h * dx^(3*k) * h⁻¹).prod

/-- In the remaining class, insertions with a common conjugate of A modulo A²
reduce to one inner exponent. At even total multiplicity the conjugator is unrestricted. -/
theorem remaining_insertions (g : F) (insertions : List (F × ℤ))
    (common : ∀ z ∈ insertions, rowProjection (dx^(2 : ℕ)) (z.1 * dx * z.1⁻¹) =
      rowProjection (dx^(2 : ℕ)) (g * dx * g⁻¹))
    (odd : (insertions.map Prod.snd).sum % 2 = 1 → readsAsY g 1 0) :
    let c := correction Y 0 2 1 * cubeProduct insertions
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  let π := rowProjection (dx^(2 : ℕ))
  have per : (π dx)^2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have powers (k : ℤ) : (π dx)^(3*k) = (π dx)^k := by
    calc
      _ = (π dx)^((3*k)%2) := zpow_eq_zpow_emod' _ per
      _ = (π dx)^(k%2) := congrArg (fun t : ℤ => (π dx)^t) (by omega)
      _ = _ := (zpow_eq_zpow_emod' k per).symm
  have product (zs : List (F × ℤ)) (hz : ∀ z ∈ zs, π (z.1 * dx * z.1⁻¹) = π (g * dx * g⁻¹)) :
      π (cubeProduct zs) = (π (g * dx * g⁻¹))^(zs.map Prod.snd).sum := by
    induction zs with
    | nil => simp [cubeProduct]
    | cons z zs ih =>
      obtain ⟨h,k⟩ := z
      have head := hz (h,k) List.mem_cons_self
      have tail := ih (fun z h => hz z (List.mem_cons_of_mem _ h))
      change π ((h * dx^(3*k) * h⁻¹) * cubeProduct zs) =
        (π (g * dx * g⁻¹))^(k+(zs.map Prod.snd).sum)
      rw [map_mul,tail,zpow_add]
      congr 1
      simp only [map_mul,map_inv,map_zpow,powers]
      simpa only [map_mul,map_inv,conj_zpow] using congrArg (fun t => t^k) head
  apply of_reading g 1 (insertions.map Prod.snd).sum 0 odd
  change π (correction Y 0 2 1 * cubeProduct insertions) =
    π (correction g 1 (insertions.map Prod.snd).sum 0)
  rw [map_mul,product insertions common]
  simp [correction, map_zpow, map_pow, conj_zpow]
  simpa [dx] using per

/-- One pair of cubic insertions with different conjugators, in the order y then x. -/
def mixedPair : F := correction Y 0 3 0 * correction X 0 3 0

private def mixedAction := action (p := 47) (unit !![0,46;1,14] !![14,1;46,0])
  (unit !![17,8;2,1] !![1,39;45,17])

private theorem mixed_readings :
    Scalar ((mixedAction dx)^2) ∧ Scalar ((mixedAction mixedPair)^12) ∧
    Scalar (mixedAction (powerCandidate 6 * correction Y 0 2 1) * mixedAction mixedPair) ∧
    (mixedAction r).val.trace ≠ (mixedAction e).val.trace := by decide +kernel

/-- In the remaining cubic class this pair may be repeated any number congruent to one
modulo twelve. Arbitrary corrections with the same reading modulo A² also work. -/
theorem remaining_mixed_pairs (n : ℤ) (hn : n%12 = 1) {c : F}
    (same : rowProjection (dx^(2 : ℕ)) c =
      rowProjection (dx^(2 : ℕ)) (correction Y 0 2 1 * mixedPair^n)) :
    Block r f (powerCandidate 6 * c) ∧ ¬ Block (powerCandidate 6 * c) r e := by
  obtain ⟨square,period,base,apart⟩ := mixed_readings
  have pair_mem := (rowNormal dx).mul_mem (CubicCover.correction_mem Y 0 3 0)
    (CubicCover.correction_mem X 0 3 0)
  apply CubicCover.of_central_action mixedAction 6
    ((rowNormal dx).mul_mem (CubicCover.correction_mem Y 0 2 1) ((rowNormal dx).zpow_mem pair_mem n))
    (Power54.central_of_scalar square) _ (fun h => apart (Power48.trace_of_conjugate h)) same
  rw [← mul_assoc,map_mul,map_zpow]
  apply Power54.central_mul_zpow_at_residue (m := 12) (a := 1) _ (Power54.central_of_scalar period) hn
  simpa only [pow_one] using Power54.central_of_scalar base

/-- Every cubic coset of corrections realizes every square-quotient reading of a correction. -/
theorem square_readings_in_cubic_class {v w : F} (hv : v ∈ rowNormal dx) (hw : w ∈ rowNormal dx) :
    ∃ c : F, rowProjection (dx^(3 : ℕ)) c = rowProjection (dx^(3 : ℕ)) v ∧
      rowProjection (dx^(2 : ℕ)) c = rowProjection (dx^(2 : ℕ)) w := by
  let π := rowProjection (dx^(2 : ℕ))
  have surj : Function.Surjective π := QuotientGroup.mk'_surjective _
  have square : π (dx^2) = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have cube : π (dx^3) = π dx := by
    calc
      π (dx^3) = π (dx^2 * dx) := congrArg π (pow_succ dx 2)
      _ = _ := by rw [map_mul,square,one_mul]
  have images : (rowNormal (dx^3)).map π = (rowNormal dx).map π := by
    simp only [rowNormal,Subgroup.map_normalClosure _ π surj,Set.image_singleton,cube]
  have inside : π (v⁻¹*w) ∈ (rowNormal (dx^3)).map π := images ▸
    Subgroup.mem_map_of_mem π ((rowNormal dx).mul_mem ((rowNormal dx).inv_mem hv) hw)
  obtain ⟨n,hn,read⟩ := inside
  refine ⟨v*n,?_,?_⟩
  · have killed : rowProjection (dx^(3 : ℕ)) n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
    rw [map_mul,killed,mul_one]
  · change π (v*n) = π w
    rw [map_mul,read,map_mul,map_inv,mul_inv_cancel_left]

open Lean in
run_cmd do
  for n in [``readings_210,``of_reading,``all_mod_two,``y_powers,``all_exponents,``conjugator_class,
      ``cubic_readings,``target_mod_three,``cubic_y_powers,``one_mod_three,``two_mod_three,
      ``necessary_cubic_class,``remaining_insertions,``remaining_mixed_pairs,
      ``square_readings_in_cubic_class] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.YConjugator
