import AK3LiftCubicTrial
import Mathlib.Tactic.Eval

/-! A characteristic-three triangular representation for corrections of the cubic trial. -/
namespace AK3.Lift.CubicSecondTrial

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open CubicTarget CubicConjugators CubicTrial PackedMatrix
open SingleCorrection (dx)

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private abbrev T := Table 29 3
private instance : Inhabited T := ⟨1⟩
private instance : Fact (3 < base) := ⟨by decide⟩
private instance : Fact (29*(3*3) < base) := ⟨by decide⟩

private def trit (a i : ℕ) := a / 3^i % 3

/-- Coefficients of t¹⁴ in the original fourteen-dimensional basis. -/
private def reduction : Array ℕ := #[2,0,1,0,0,2,1,2,1,0,0,1,0,1]

private def shift (a : ℕ) : ℕ :=
  (List.range 14).foldr (fun i n =>
    ((if i=0 then 0 else trit a (i-1)) + trit a 13 * reduction[i]!) % 3 + 3*n) 0

/-- Two fourteen-coordinate vectors and a homogeneous coordinate. The five
arguments encode the entries (00,01,02,11,12) of an upper triangular matrix. -/
def blocks (a b c d e : ℕ) : T := Table.from 29 3 fun i j =>
  if i < 14 then
    if j < 14 then trit (shift^[j] a) i
    else if j < 28 then trit (shift^[j-14] b) i else trit c i
  else if i < 28 then
    if j < 14 then 0 else if j < 28 then trit (shift^[j-14] d) (i-14) else trit e (i-14)
  else if j=28 then 1 else 0

/-- Only canonical packed rows enter the certificate. -/
private def stored (a : Array ℕ) (hn : a.size = 29 := by decide +kernel)
    (hc : (⟨a,hn⟩ : Grid 29) = build 29 3 (fun i j => entry 3 a[i]! j) := by decide +kernel) : T :=
  ⟨⟨a,hn⟩,_,hc⟩

local macro "tri(" a:num "," b:num "," c:num "," d:num "," e:num ")" : term =>
  `(stored (eval% (blocks $a $b $c $d $e).rows.toArray))

private def xMat := tri(81,0,0,27,0)
private def xiMat := tri(1401100,0,0,4203300,0)
private def yMat := tri(650228,1683552,210797,1683552,1)
private def yiMat := tri(2264904,4351851,1812279,2461127,4686028)

private def unit (a b : T) (hl : a*b = 1 := by decide +kernel)
    (hr : b*a = 1 := by decide +kernel) : Tˣ := ⟨a,b,hl,hr⟩

/-- The triangular action in 29 homogeneous coordinates over the field of three elements. -/
def at29 : F →* Tˣ := FreeGroup.lift fun i => if i = 0 then unit xMat xiMat else unit yMat yiMat

section Readings
variable {n : ℕ} [Fact (n * (3*3) < base)]

structure MatrixReading (rep : F →* (Table n 3)ˣ) (w : F) where
  value : Table n 3
  sound : (rep w).val = value

variable {rep : F →* (Table n 3)ˣ}

def MatrixReading.mul {u v : F} (a : MatrixReading rep u) (b : MatrixReading rep v) : MatrixReading rep (u*v) :=
  ⟨a.value*b.value, by rw [map_mul,Units.val_mul,a.sound,b.sound]⟩

def MatrixReading.pow {u : F} (a : MatrixReading rep u) (n : ℕ) : MatrixReading rep (u^n) :=
  ⟨a.value^n, by rw [map_pow,Units.val_pow_eq_pow_val,a.sound]⟩

def MatrixReading.cache {u : F} (a : MatrixReading rep u) (v : Table n 3)
    (h : a.value = v := by decide +kernel) : MatrixReading rep u := ⟨v,a.sound.trans h⟩

def MatrixReading.rev {u : F} (a : MatrixReading rep u) (b : Table n 3)
    (hb : b*a.value = 1 := by decide +kernel) : MatrixReading rep u⁻¹ := by
  refine ⟨b, ?_⟩
  rw [map_inv]
  apply (rep u).isUnit.mul_left_inj.mp
  rw [← Units.val_mul,inv_mul_cancel,Units.val_one,a.sound,hb]

def MatrixReading.rename {u v : F} (a : MatrixReading rep u) (h : u = v) : MatrixReading rep v := ⟨a.value, h ▸ a.sound⟩

end Readings

private abbrev Reading := MatrixReading at29
local infixl:70 " ⋄ " => MatrixReading.mul

private def rx : Reading X := ⟨xMat,rfl⟩
private def ry : Reading Y := ⟨yMat,rfl⟩
private def rxi : Reading X⁻¹ := rx.rev xiMat
private def ryi : Reading Y⁻¹ := ry.rev yiMat

private def rr : Reading r :=
  ((rx.pow 2 ⋄ ryi.pow 5 ⋄ rxi ⋄ ry.pow 5).cache tri(81,2675413,4634028,27,4216068)).rename (by rw [r_form]; group)
private def rri : Reading r⁻¹ := rr.rev tri(1401100,4016371,1362046,4203300,3889587)

private def re : Reading e :=
  ((rx.pow 2 ⋄ ryi ⋄ rxi ⋄ ry).cache tri(81,2446990,3672872,27,2130478)).rename (e_form.symm)
private def rei : Reading e⁻¹ := re.rev tri(1401100,1994598,1824858,4203300,3677023)

private def ra : Reading dx :=
  (rx ⋄ rr ⋄ rxi ⋄ rri).cache tri(1,3304488,1200572,1,1708705)

private def rf : Reading f :=
  ((rxi ⋄ ry.pow 3 ⋄ rx ⋄ ryi.pow 4).cache tri(2264904,2260491,2481756,2461127,3854295)).rename (by rw [f_form]; group)

private def rz : Reading trialWord :=
  ((rxi.pow 5 ⋄ ryi.pow 4 ⋄ rx.pow 29).cache tri(1,4714935,3110891,1,3448171)).rename (by unfold trialWord; group)
private def rzi : Reading trialWord⁻¹ := rz.rev tri(1,2459163,3126051,1,2111186)

private def rd : Reading discrepancy :=
  (rz ⋄ rr ⋄ rzi ⋄ rei).cache tri(1,0,2672898,1,0)

private def rb : Reading (trialWord*r*trialWord⁻¹) :=
  ((rd ⋄ re).cache tri(81,2446990,1536305,27,2130478)).rename (by unfold discrepancy; group)

private theorem relations : at29 cube = 1 ∧ at29 middle = 1 := by
  constructor <;> apply Units.ext
  · exact (ra.pow 3).sound.trans (by decide +kernel)
  · let a := rf ⋄ rr.pow 6 ⋄ (ry ⋄ ra.pow 2 ⋄ ryi ⋄ ra)
    have eq : f*r^6*(Y*dx^2*Y⁻¹*dx) = middle := by
      simp [middle,v,CubicCover.correction,powerCandidate]
    rw [← eq]
    exact a.sound.trans (by decide +kernel)

def fromQ : Q →* Tˣ := QuotientGroup.lift _ at29
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · exact relations.2
    · change at29 ⁅cube,X⁆ = 1
      simp [map_commutatorElement,relations.1]
    · change at29 ⁅cube,Y⁆ = 1
      simp [map_commutatorElement,relations.1]))

theorem fromQ_project (w : F) : fromQ (CubicTarget.project w) = at29 w := rfl

def generator (i : Fin 13) := translateD ((i.val : ℤ)-6)
/-- Any factor may also use an arbitrary multiple of the certified period of y. -/
def corrections : Subgroup F := Subgroup.closure (Set.range fun i : Fin 13 × ℤ =>
  translateD ((i.1.val : ℤ)-6+597871*i.2))

private theorem period_y : (at29 Y)^(597871 : ℤ) = 1 := by
  apply Units.ext
  change (at29 Y ^ (597871 : ℕ)).val = 1
  rw [Units.val_pow_eq_pow_val,ry.sound]
  decide +kernel

private theorem periodic_conj {G : Type*} [Group G] (y d : G)
    (period : y^(597871 : ℤ) = 1) (i k : ℤ) :
    y^(i+597871*k)*d*(y^(i+597871*k))⁻¹ = y^i*d*(y^i)⁻¹ := by
  rw [zpow_add,zpow_mul,period,one_zpow,mul_one]

private theorem periodic (i : Fin 13) (k : ℤ) :
    at29 (translateD ((i.val : ℤ)-6+597871*k)) = at29 (generator i) := by
  simp only [translateD,generator,map_mul,map_inv,map_zpow]
  exact periodic_conj (at29 Y) (at29 discrepancy) period_y _ _

private def shiftAt (i : Fin 13) : T := #[
  tri(1,0,2845157,1,0), tri(1,0,2786578,1,0),
  tri(1,0,1640711,1,0), tri(1,0,3694140,1,0),
  tri(1,0,1807393,1,0), tri(1,0,1819472,1,0),
  tri(1,0,2672898,1,0), tri(1,0,3044289,1,0),
  tri(1,0,2259912,1,0), tri(1,0,1608462,1,0),
  tri(1,0,1307747,1,0), tri(1,0,2703402,1,0),
  tri(1,0,2515476,1,0)][i.val]!

private def nextProduct (i : Fin 12) : T := #[
  tri(650228,1683552,2977680,1683552,1), tri(650228,1683552,1772449,1683552,1),
  tri(650228,1683552,3353732,1683552,1), tri(650228,1683552,1998252,1683552,1),
  tri(650228,1683552,1949338,1683552,1), tri(650228,1683552,2863922,1683552,1),
  tri(650228,1683552,2701442,1683552,1), tri(650228,1683552,2451017,1683552,1),
  tri(650228,1683552,1799576,1683552,1), tri(650228,1683552,1496428,1683552,1),
  tri(650228,1683552,2835467,1683552,1), tri(650228,1683552,2174897,1683552,1)][i.val]!

private theorem step_at (i : Fin 12) : yMat * shiftAt i.castSucc = shiftAt i.succ * yMat := by
  calc
    _ = nextProduct i := by fin_cases i <;> decide +kernel
    _ = _ := by symm; fin_cases i <;> decide +kernel

private theorem gen_read (i : Fin 13) : (at29 (generator i)).val = shiftAt i := by
  induction i using Fin.induction with
  | zero =>
    have wordEq : generator 0 = (Y⁻¹)^6*discrepancy*Y^6 := by
      unfold generator translateD
      norm_num
    rw [wordEq]
    exact (ryi.pow 6 ⋄ rd ⋄ ry.pow 6).sound.trans (by decide +kernel)
  | succ i ih =>
    have wordEq : generator i.succ * Y = Y * generator i.castSucc := by
      unfold generator translateD
      have h : (i.succ.val : ℤ)-6 = 1+((i.castSucc.val : ℤ)-6) := by simp; omega
      rw [h,zpow_add,zpow_one]
      group
    apply (at29 Y).isUnit.mul_left_inj.mp
    have h := congrArg (fun w : F => (at29 w).val) wordEq
    simp only [map_mul,Units.val_mul,ih,ry.sound] at h
    exact h.trans (step_at i)

private def measure : T := Table.from 29 3 fun i j =>
  if i = 0 then (if j < 14 then trit 2362053 j else if j=28 then 2 else 0) else 0
private def observer : T := Table.from 29 3 fun i j =>
  if i = 0 then (if j < 14 then trit 3647165 j else if j < 28 then trit 2257580 (j-14) else 0) else 0
private def point : T := Table.from 29 3 fun i j =>
  if j = 0 then (if i < 14 then trit 4210125 i else if i < 28 then trit 646590 (i-14) else 1) else 0

private theorem measure_readings :
    (at29 (trialWord*r*trialWord⁻¹)).val.mat * point.mat = point.mat ∧
    observer.mat * (at29 e).val.mat = observer.mat + measure.mat ∧ measure.mat * point.mat ≠ 0 := by
  rw [rb.sound,re.sound,← mat_mul,← mat_mul,← mat_mul]
  have fixed : rb.value * point = point := by decide +kernel
  refine ⟨congrArg Table.mat fixed,?_,?_⟩
  · rw [← CubicConjugators.mat_plus]
    exact congrArg Table.mat (by decide +kernel)
  · intro h
    have bad := congrArg (fun a : Matrix (Fin 29) (Fin 29) (ZMod 3) => a 0 0) h
    exact (by decide +kernel : (measure * point).mat 0 0 ≠ 0) bad

private theorem stable (i : Fin 13) : measure * shiftAt i = measure := by
  fin_cases i <;> decide +kernel

private theorem corrections_stabilize : corrections ≤ CubicConjugators.rowStabilizer at29 measure := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨⟨i,k⟩,rfl⟩
    change measure * (at29 (translateD ((i.val : ℤ)-6+597871*k))).val = measure
    rw [periodic,gen_read,stable])

private theorem excludes_stabilizer {h : F} (hh : h ∈ CubicConjugators.rowStabilizer at29 measure) :
    CubicTarget.project ((h*trialWord)*r*(h*trialWord)⁻¹) ≠ CubicTarget.project e := by
  have keep : measure*(at29 h).val = measure := hh
  intro he
  have regroup : (h*trialWord)*r*(h*trialWord)⁻¹ = h*(trialWord*r*trialWord⁻¹)*h⁻¹ := by group
  rw [regroup] at he
  have eq : at29 (h*(trialWord*r*trialWord⁻¹)*h⁻¹) = at29 e := by
    simpa only [fromQ_project] using congrArg fromQ he
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at eq
  have eq' := congrArg (fun u : Tˣ => u.val.mat) eq
  simp only [Units.val_mul,mat_mul] at eq'
  have keep' := congrArg Table.mat keep
  rw [mat_mul] at keep'
  obtain ⟨fix,observe,nonzero⟩ := measure_readings
  exact CubicConjugators.incompatible_readings (g := (at29 h).val.mat)
    (b := (at29 (trialWord*r*trialWord⁻¹)).val.mat) (e := (at29 e).val.mat)
    (point := point.mat) (measure := measure.mat) (observer := observer.mat) fix observe nonzero keep' eq'

/-- Products of any length are excluded, including arbitrary period shifts of the indices. -/
theorem excludes_corrections {h : F} (hh : h ∈ corrections) :
    CubicTarget.project ((h*trialWord)*r*(h*trialWord)⁻¹) ≠ CubicTarget.project e :=
  excludes_stabilizer (corrections_stabilize hh)

theorem corrected_fails : CubicTarget.project (corrected*r*corrected⁻¹) ≠ CubicTarget.project e := by
  have gen (i : Fin 13) : generator i ∈ corrections := Subgroup.subset_closure ⟨(i,0), by simp [generator]⟩
  apply excludes_corrections
  exact corrections.mul_mem (corrections.mul_mem
    (by simpa [generator,translateD] using gen 6)
    (by simpa [generator,translateD] using gen 7))
    (by simpa [generator,translateD] using gen 5)

/-- This excludes the same conjugators after every cubic insertion in the remaining class. -/
theorem excludes_after_insertions {c h : F} (same : rowProjection cube c = rowProjection cube v)
    (hh : h ∈ corrections) : rowProjection (powerCandidate 6*c) ((h*trialWord)*r*(h*trialWord)⁻¹) ≠
      rowProjection (powerCandidate 6*c) e :=
  fun eq => excludes_corrections hh (witness_in_quotient same eq)

theorem corrected_fails_after_insertions {c : F} (same : rowProjection cube c = rowProjection cube v) :
    rowProjection (powerCandidate 6*c) (corrected*r*corrected⁻¹) ≠ rowProjection (powerCandidate 6*c) e :=
  fun eq => corrected_fails (witness_in_quotient same eq)

private theorem window_mem (k : ℤ) (hk : (k+6)%597871 < 13) : translateD k ∈ corrections := by
  let i : Fin 13 := ⟨((k+6)%597871).toNat,by omega⟩
  have hi : (i.val : ℤ) = (k+6)%597871 := Int.toNat_of_nonneg (by omega)
  apply Subgroup.subset_closure
  refine ⟨(i,(k+6)/597871),?_⟩
  apply congrArg translateD
  change (i.val : ℤ)-6+597871*((k+6)/597871) = k
  rw [hi]
  omega

private theorem cube_erases (k n : ℤ) (hn : n%3 = 0) :
    (translateD k)^n ∈ CubicConjugators.rowStabilizer at29 measure := by
  have per : (at29 discrepancy)^3 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val,rd.sound]
    decide +kernel)
  have per' : (at29 (translateD k))^3 = 1 := by
    simp only [translateD,map_mul,map_inv,conj_pow,per,mul_one,mul_inv_cancel]
  change measure*(at29 ((translateD k)^n)).val = measure
  rw [map_zpow,zpow_eq_zpow_emod' n per']
  change measure*((at29 (translateD k))^(n%3)).val = measure
  rw [hn,zpow_zero,Units.val_one,mul_one]

private theorem product_in_window (xs : List (ℤ × ℤ))
    (h : ∀ p ∈ xs, p.2%3 ≠ 0 → (p.1+6)%597871 < 13) :
    shiftProduct xs ∈ CubicConjugators.rowStabilizer at29 measure := by
  induction xs with
  | nil => exact (CubicConjugators.rowStabilizer at29 measure).one_mem
  | cons p xs ih =>
    apply (CubicConjugators.rowStabilizer at29 measure).mul_mem _ (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
    by_cases hn : p.2%3 = 0
    · exact cube_erases _ _ hn
    · exact corrections_stabilize (corrections.zpow_mem (window_mem p.1 (h p (by simp) hn)) p.2)

/-- Both finite tests constrain the same list, with an effective multiplicity outside the window. -/
theorem necessary_shift_conditions {c : F} (same : rowProjection cube c = rowProjection cube v)
    (xs : List (ℤ × ℤ))
    (h : rowProjection (powerCandidate 6*c)
      ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) = rowProjection (powerCandidate 6*c) e) :
    (shiftParity xs = 7 ∨ shiftParity xs = 11) ∧ ∃ p ∈ xs, p.2%3 ≠ 0 ∧ 13 ≤ (p.1+6)%597871 := by
  refine ⟨(shift_test_iff xs).mp (necessary_at_180 same h),?_⟩
  by_contra! hall
  exact excludes_stabilizer (product_in_window xs hall) (witness_in_quotient same h)

/-- Keep the free-group power symbolic; only its matrix power needs expansion. -/
irreducible_def exampleIndex : ℕ := 236381

/-- A single translate outside the excluded window. It separates the scope of the two tests. -/
def singleShiftTrial : F := shiftProduct [((exampleIndex : ℤ),-1)] * trialWord

private def rc : Reading corrected :=
  (rd ⋄ (ry ⋄ rd ⋄ ryi) ⋄ (ryi ⋄ rd ⋄ ry) ⋄ rz).cache tri(1,4714935,2055193,1,3448171)

theorem corrected_fails_at_29 : at29 (corrected*r*corrected⁻¹) ≠ at29 e := by
  intro h
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at h
  have eq := congrArg (fun a : Tˣ => a.val) h
  simp only [Units.val_mul,rc.sound,rr.sound,re.sound] at eq
  have left : (rc.value*rr.value).mat 1 28 = 2 := by decide +kernel
  have right : (re.value*rc.value).mat 1 28 = 1 := by decide +kernel
  rw [eq,right] at left
  exact (by decide : (1 : ZMod 3) ≠ 2) left

private def farY : Reading (Y^exampleIndex) :=
  (ry.pow exampleIndex).cache tri(1275760,78473,4558525,1163109,226508) (by
    rw [exampleIndex_def]; decide +kernel)
private def farYi : Reading (Y^exampleIndex)⁻¹ := farY.rev tri(163,4743790,661599,3367097,34570)
private def rdi : Reading discrepancy⁻¹ := rd.rev tri(1,0,3731700,1,0)

private theorem single_word (n : ℕ) :
    Y^n * discrepancy⁻¹ * (Y^n)⁻¹ * trialWord = shiftProduct [((n : ℤ),-1)] * trialWord := by
  simp [shiftProduct,translateD,mul_assoc]

private def farTrial : Reading singleShiftTrial :=
  ((farY ⋄ rdi ⋄ farYi ⋄ rz).cache tri(1,4714935,3230054,1,3448171)).rename (by
    unfold singleShiftTrial
    exact single_word exampleIndex)

private theorem conjugates_of_reading {w : F} (a : Reading w) (eq : a.value*rr.value = re.value*a.value) :
    at29 (w*r*w⁻¹) = at29 e := by
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simpa only [Units.val_mul,a.sound,rr.sound,re.sound] using eq

theorem single_shift_at_29 : at29 (singleShiftTrial*r*singleShiftTrial⁻¹) = at29 e := by
  let common := tri(81,2871313,4242212,27,2170495)
  exact conjugates_of_reading farTrial ((by decide +kernel : farTrial.value*rr.value = common).trans
    (by decide +kernel : re.value*farTrial.value = common).symm)

private theorem reject_parity (xs : List (ℤ × ℤ)) (bad : ¬ (shiftParity xs = 7 ∨ shiftParity xs = 11)) :
    at180 ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) ≠ at180 e :=
  fun h => bad ((shift_test_iff xs).mp h)

theorem single_shift_fails_at_180 : at180 (singleShiftTrial*r*singleShiftTrial⁻¹) ≠ at180 e := by
  unfold singleShiftTrial
  apply reject_parity
  rw [exampleIndex_def]
  decide +kernel

/-- A trial whose three shifts occupy the residue classes 0, 1, 3 modulo four. -/
def tripleTrial : F :=
  (Y^120 * discrepancy⁻¹ * (Y⁻¹)^120) * ((Y⁻¹)^59 * discrepancy * Y^59) *
    ((Y⁻¹)^37 * discrepancy * Y^37) * trialWord

theorem triple_as_shifts : tripleTrial = shiftProduct [(120,-1),(-59,1),(-37,1)] * trialWord := by
  simp [tripleTrial,shiftProduct,translateD,mul_assoc]

theorem triple_at_180 : at180 (tripleTrial*r*tripleTrial⁻¹) = at180 e := by
  rw [triple_as_shifts]
  exact (shift_test_iff _).mpr (by decide +kernel)

private def factor1 : Reading (Y^120 * discrepancy⁻¹ * (Y⁻¹)^120) :=
  ((ry.pow 120) ⋄ rdi ⋄ (ryi.pow 120)).cache tri(1,0,476098,1,0)

private def factor2 : Reading ((Y⁻¹)^59 * discrepancy * Y^59) :=
  ((ryi.pow 59) ⋄ rd ⋄ (ry.pow 59)).cache tri(1,0,413905,1,0)

private def factor3 : Reading ((Y⁻¹)^37 * discrepancy * Y^37) :=
  ((ryi.pow 37) ⋄ rd ⋄ (ry.pow 37)).cache tri(1,0,2250337,1,0)

private def tripleRead : Reading tripleTrial :=
  (factor1 ⋄ factor2 ⋄ factor3 ⋄ rz).cache tri(1,4714935,3230054,1,3448171)

theorem triple_at_29 : at29 (tripleTrial*r*tripleTrial⁻¹) = at29 e := by
  let common := tri(81,2871313,4242212,27,2170495)
  exact conjugates_of_reading tripleRead ((by decide +kernel : tripleRead.value*rr.value = common).trans
    (by decide +kernel : re.value*tripleRead.value = common).symm)

open Lean in
run_cmd do
  for n in [``excludes_corrections,``corrected_fails,``excludes_after_insertions,``corrected_fails_after_insertions,``necessary_shift_conditions,
      ``corrected_fails_at_29,``single_shift_at_29,``single_shift_fails_at_180,``triple_at_180,``triple_at_29] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicSecondTrial
