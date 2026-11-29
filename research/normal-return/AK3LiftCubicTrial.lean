import AK3LiftCubicConjugators

/-! A binary lift on ordered pairs of the ten-point action distinguishes the trial word in Q. -/
namespace AK3.Lift.CubicTrial

open scoped commutatorElement
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open CubicTarget CubicConjugators

abbrev Label := Fin 10
abbrev Pair := {p : Label × Label // p.1 ≠ p.2}
abbrev Sheet := Pair × ZMod 2

/-- The same permutation acts on both entries of an ordered pair of distinct points. -/
private def onPairs (σ : Equiv.Perm Label) : Equiv.Perm Pair where
  toFun p := ⟨(σ p.val.1, σ p.val.2), fun h => p.property (σ.injective h)⟩
  invFun p := ⟨(σ.symm p.val.1, σ.symm p.val.2), fun h => p.property (σ.symm.injective h)⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)

private def sx : Equiv.Perm Label where
  toFun := ![1,2,4,8,6,7,9,0,3,5]
  invFun := ![7,0,1,8,2,9,4,5,3,6]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def sy : Equiv.Perm Label where
  toFun := ![1,2,3,0,5,6,7,4,8,9]
  invFun := ![3,0,1,2,7,4,5,6,8,9]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- In row i, bit j is the change of sheet over the ordered pair (i,j). -/
private def binaryShift (rows : Array ℕ) (p : Pair) : ZMod 2 :=
  if rows[p.val.1.val]!.testBit p.val.2.val then 1 else 0

/-- Lift the ten-point action to the two sheets above each of its 90 ordered pairs. -/
def at180 : F →* Equiv.Perm Sheet := FreeGroup.lift fun i =>
  if i = 0 then CubicCover.lift (onPairs sx) (binaryShift #[90,512,17,165,835,902,522,520,156,96])
  else CubicCover.lift (onPairs sy) (binaryShift #[34,512,17,196,96,8,554,8,0,40])

private abbrev Raw := (Label × Label) × ZMod 2
private def forget (p : Sheet) : Raw := (p.1.val, p.2)

private theorem forget_inj : Function.Injective forget := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ : a.val = c.val := congrArg Prod.fst h
  have h₂ : b = d := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext h₁) h₂

/-- A cached action. Four bits encode each image of a label. Bit 10*i+j
of the second integer records the sheet flip at (i,j). -/
private structure Stamp where
  labels : ℕ
  flips : ℕ

private def Stamp.step (s : Stamp) (p : Raw) : Raw :=
  let next (i : Label) : Label := Fin.ofNat 10 ((s.labels >>> (4*i.val)) % 16)
  ((next p.1.1, next p.1.2), p.2 + if s.flips.testBit (10*p.1.1.val+p.1.2.val) then 1 else 0)

private structure Reading (w : F) where
  step : Raw → Raw
  sound : ∀ p, forget (at180 w p) = step (forget p)

private def Reading.mul {u v : F} (a : Reading u) (b : Reading v) : Reading (u*v) where
  step := a.step ∘ b.step
  sound p := by rw [map_mul,Equiv.Perm.mul_apply,a.sound,b.sound]; rfl

private def Reading.times {u : F} (a : Reading u) : (n : ℕ) → Reading (u^n)
  | 0 => { step := id, sound := by simp }
  | n+1 => (pow_succ u n).symm ▸ (a.times n).mul a

private def Reading.cache {w : F} (a : Reading w) (s : Stamp)
    (ok : ∀ p, a.step p = s.step p := by decide +kernel) : Reading w :=
  ⟨s.step, fun p => (a.sound p).trans (ok _)⟩

private def Reading.reverse {w : F} (a : Reading w) (s : Stamp)
    (ok : ∀ p, s.step (a.step p) = p := by decide +kernel) : Reading w⁻¹ where
  step := s.step
  sound p := by
    have h := a.sound (at180 w⁻¹ p)
    rw [map_inv] at h ⊢
    change forget ((at180 w) ((at180 w).symm p)) = a.step (forget ((at180 w).symm p)) at h
    rw [(at180 w).apply_symm_apply p] at h
    change forget ((at180 w).symm p) = s.step (forget p)
    rw [h,ok]

private def Reading.rename {u v : F} (a : Reading u) (h : u = v) : Reading v := h ▸ a

private def readX : Reading X :=
  ⟨Stamp.step ⟨0x5309768421, 0x1809c8220ae1b43294118005a⟩, by decide +kernel⟩

private def readY : Reading Y :=
  ⟨Stamp.step ⟨0x9847650321, 0xa0000222a020603101180022⟩, by decide +kernel⟩

private def readXi : Reading X⁻¹ := readX.reverse ⟨0x6354928107, 0x490930f62ea004254420d1120⟩
private def readYi : Reading Y⁻¹ := readY.reverse ⟨0x9865472103, 0x10400914013000108a0011098⟩

private def readR : Reading r :=
  (((((readX.times 2).mul (readYi.times 5)).mul readXi).mul (readY.times 5)).cache
    ⟨0x649175823, 0x61e5903528935a6a00935578a⟩).rename (by rw [r_form]; group)
private def readRi : Reading r⁻¹ := readR.reverse
  ⟨0x6248370159, 0x1889c55aa9045281d7c8ca55c⟩

private def readE : Reading e :=
  (((((readX.times 2).mul readYi).mul readXi).mul readY).cache
    ⟨0x649175823, 0x20ca24242cd24a2e12681468e⟩).rename e_form.symm
private def readEi : Reading e⁻¹ := readE.reverse
  ⟨0x6248370159, 0x48a2305816544684d6889a41c⟩

private def readA : Reading SingleCorrection.dx :=
  ((((readX.mul readR).mul readXi).mul readRi).cache
    ⟨0x437926815, 0x3e231d49ae22c44102a1aa00e⟩).rename (by rfl)

private def readF : Reading f :=
  ((((readXi.mul (readY.times 3)).mul readX).mul (readYi.times 4)).cache
    ⟨0x2186493507, 0x5e87a0368ae3a8f1560888158⟩).rename (by rw [f_form]; group)

private def readZ : Reading trialWord :=
  ((((readXi.times 5).mul (readYi.times 4)).mul (readX.times 29)).cache
    ⟨0x9876543210, 0x194651979ae68651979a1979a⟩).rename (by unfold trialWord; group)
private def readZi : Reading trialWord⁻¹ := readZ.reverse
  ⟨0x9876543210, 0x194651979ae68651979a1979a⟩

/-- Difference of the two endpoint readings for the old trial. -/
def discrepancy : F := trialWord*r*trialWord⁻¹*e⁻¹

private def readW : Reading discrepancy :=
  ((((readZ.mul readR).mul readZi).mul readEi).cache
    ⟨0x9876543210, 0x7422f8be2f7422f741d0741d0⟩).rename (by rfl)

/-- Correct the old trial by three conjugates of its discrepancy. -/
def corrected : F := discrepancy * (Y*discrepancy*Y⁻¹) * (Y⁻¹*discrepancy*Y) * trialWord

private def readC : Reading corrected :=
  ((((readW.mul ((readY.mul readW).mul readYi)).mul ((readYi.mul readW).mul readY)).mul readZ).cache
    ⟨0x9876543210, 0x7961a86a1a869e57961a7961a⟩).rename (by rfl)

private theorem identity_of_reading {w : F} (a : Reading w)
    (h : ∀ p, a.step p = p) : at180 w = 1 := by
  apply Equiv.ext
  intro p
  exact forget_inj ((a.sound p).trans (h _))

private theorem relations : at180 middle = 1 ∧ at180 cube = 1 := by
  constructor
  · let a := (readF.mul (readR.times 6)).mul (((readY.mul (readA.times 2)).mul readYi).mul readA)
    have wordEq : f*r^6*(Y*SingleCorrection.dx^2*Y⁻¹*SingleCorrection.dx) = middle := by
      simp [middle, v, CubicCover.correction, powerCandidate]
    rw [← wordEq]
    exact identity_of_reading a (by decide +kernel)
  · exact identity_of_reading (readA.times 3) (by decide +kernel)

def fromQ : Q →* Equiv.Perm Sheet := QuotientGroup.lift _ at180
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · exact relations.1
    · change at180 ⁅cube,X⁆ = 1
      simp [map_commutatorElement,relations.2]
    · change at180 ⁅cube,Y⁆ = 1
      simp [map_commutatorElement,relations.2]))

private def start : Sheet := (⟨(1,2), by decide⟩,0)
private def stop (b : ZMod 2) : Sheet := (⟨(2,8), by decide⟩,b)

private theorem separates :
    at180 (trialWord*r*trialWord⁻¹) start = stop 1 ∧ at180 e start = stop 0 := by
  constructor
  · exact forget_inj (((readZ.mul readR).mul readZi).sound start |>.trans (by decide +kernel))
  · exact forget_inj ((readE.sound start).trans (by decide +kernel))

theorem fromQ_project (w : F) : fromQ (CubicTarget.project w) = at180 w := rfl

/-- The proposed conjugator fails in the fixed quotient and hence in every actual lift. -/
theorem trial_fails : CubicTarget.project (trialWord*r*trialWord⁻¹) ≠ CubicTarget.project e := by
  intro h
  have eq : at180 (trialWord*r*trialWord⁻¹) start = at180 e start :=
    congrArg (fun t : Equiv.Perm Sheet => t start) (by simpa only [fromQ_project] using congrArg fromQ h)
  rw [separates.1,separates.2] at eq
  exact (by decide : stop 1 ≠ stop 0) eq

theorem trial_fails_after_insertions {c : F} (same : rowProjection cube c = rowProjection cube v) :
    rowProjection (powerCandidate 6*c) (trialWord*r*trialWord⁻¹) ≠ rowProjection (powerCandidate 6*c) e :=
  fun h => trial_fails (witness_in_quotient same h)

/-- A conjugator for an actual inserted middle must pass the 180-point test. -/
theorem necessary_at_180 {c z : F} (same : rowProjection cube c = rowProjection cube v)
    (h : rowProjection (powerCandidate 6*c) (z*r*z⁻¹) = rowProjection (powerCandidate 6*c) e) :
    at180 (z*r*z⁻¹) = at180 e := by
  simpa only [fromQ_project] using congrArg fromQ (witness_in_quotient same h)

theorem keeps_previous_trial {G : Type*} [Group G] (φ : F →* G)
    (old : φ (trialWord*r*trialWord⁻¹) = φ e) : φ corrected = φ trialWord := by
  have h : φ discrepancy = 1 := by
    unfold discrepancy
    rw [map_mul,old,map_inv,mul_inv_cancel]
  simp [corrected,map_mul,h]

theorem corrected_in_metabelian_images {G : Type*} [Group G] [IsMulCommutative (commutator G)]
    (θ : Q →* G) : θ (CubicTarget.project (corrected*r*corrected⁻¹)) = θ (CubicTarget.project e) := by
  let φ := θ.comp CubicTarget.project
  have old : φ (trialWord*r*trialWord⁻¹) = φ e := trial_in_metabelian_images θ
  change φ (corrected*r*corrected⁻¹) = φ e
  simpa only [map_mul, map_inv, keeps_previous_trial φ old] using
    old

theorem corrected_at_180 : at180 (corrected*r*corrected⁻¹) = at180 e := by
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul,← map_mul,← map_mul]
  apply Equiv.ext
  intro p
  apply forget_inj
  rw [(readC.mul readR).sound, (readE.mul readC).sound]
  exact (by decide +kernel : ∀ q, (readC.mul readR).step q = (readE.mul readC).step q) _

/-- The fixed quotient has an integer character assigning weights 1 and 6 to x and y. -/
private def weight : F →* Multiplicative ℤ := FreeGroup.lift fun i =>
  Multiplicative.ofAdd (if i = 0 then 1 else 6)

private def weightQ : Q →* Multiplicative ℤ := QuotientGroup.lift _ weight
  (Subgroup.normalClosure_le_normal (by
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · change weight middle = 1
      decide +kernel
    · change weight ⁅cube,X⁆ = 1
      rw [map_commutatorElement, (Commute.all _ _).commutator_eq]
    · change weight ⁅cube,Y⁆ = 1
      rw [map_commutatorElement, (Commute.all _ _).commutator_eq]))

/-- In particular the positive and negative first-write relators of the other
family survive in Q, for every relative conjugator. -/
theorem first_write_survives {k : ℤ} (hk : k ≠ 6) (g : F) :
    CubicTarget.project (f*g*r^k*g⁻¹) ≠ 1 := by
  intro h
  have hw : weight (f*g*r^k*g⁻¹) = 1 := (congrArg weightQ h).trans weightQ.map_one
  have hf : weight f = Multiplicative.ofAdd (-6 : ℤ) := by decide +kernel
  have hr : weight r = Multiplicative.ofAdd (1 : ℤ) := by decide +kernel
  simp only [map_mul, map_inv, map_zpow,hf,hr] at hw
  have eq := congrArg Multiplicative.toAdd hw
  simp at eq
  omega

/-- A translate of the discrepancy of the first trial. -/
def translateD (k : ℤ) : F := Y^k * discrepancy * (Y^k)⁻¹

/-- Each pair gives the y-shift and the signed multiplicity of the discrepancy. -/
def shiftProduct : List (ℤ × ℤ) → F
  | [] => 1
  | (k,n) :: rest => (translateD k)^n * shiftProduct rest

private def bitAt (k : ℤ) : BitVec 4 := 1 <<< (k%4).toNat

/-- Bit j is the parity of the total multiplicity at indices congruent to j modulo four. -/
def shiftParity : List (ℤ × ℤ) → BitVec 4
  | [] => 0
  | (k,n) :: rest => (if n%2 = 0 then 0 else bitAt k) ^^^ shiftParity rest

private def flipBits (m : BitVec 4) : ℕ := #[
  0x0,0x7422f8be2f7422f741d0741d0,0x6c24f93db093e4f6c1b06c1b0,0x180601839fe7c601806018060,
  0x5c28f5c28fa3e8f5c1705c170,0x280a0d7ca0d7ca0280a0280a0,0x300c0cff3f300c0300c0300c0,0x442ef44110442ef4411044110,
  0x7821f87e1f87de0781e0781e0,0xc0300c030f3fcf0c0300c030,0x14050143af143af1405014050,0x6027f9fd80601806018060180,
  0x24090dbc902436f2409024090,0x502bf502bf501405014050140,0x482df48120b7d204812048120,0x3c0f0c3f0fc3f0f3c0f03c0f0][m.toNat]!

private def delta (m : BitVec 4) (p : Label × Label) : ZMod 2 :=
  if (flipBits m).testBit (10*p.1.val+p.2.val) then 1 else 0

private def flip (m : BitVec 4) : Equiv.Perm Sheet := CubicCover.lift 1 fun p => delta m p.val
private def turn (m : BitVec 4) (p : Raw) : Raw := (p.1,p.2 + delta m p.1)
private theorem flip_step (m : BitVec 4) (p : Sheet) : forget (flip m p) = turn m (forget p) := rfl
private theorem flip_zero : flip 0 = 1 := by decide +kernel

private theorem flip_mul (a b : BitVec 4) : flip a * flip b = flip (a ^^^ b) := by
  have law : ∀ u v : BitVec 4, flipBits (u ^^^ v) = flipBits u ^^^ flipBits v := by decide +kernel
  apply Equiv.ext
  intro p
  apply forget_inj
  rw [Equiv.Perm.mul_apply,flip_step,flip_step,flip_step]
  simp only [turn,delta,law,Nat.testBit_xor]
  have bit_add : ∀ (z : ZMod 2) (u v : Bool),
      (z + (if v then 1 else 0)) + (if u then 1 else 0) = z + (if u ^^ v then 1 else 0) := by
    decide +kernel
  exact congrArg (fun z : ZMod 2 => ((forget p).1,z)) (bit_add _ _ _)

private theorem y_eight : (at180 Y)^8 = 1 := by
  rw [← map_pow]
  exact identity_of_reading (readY.times 8) (by decide +kernel)

private def shortShift (i : Fin 8) : Reading (Y^i.val * discrepancy * (Y^i.val)⁻¹) :=
  ((readY.times i.val).mul readW).mul ((readYi.times i.val).rename (by rw [inv_pow]))

private theorem flip_shift (k : ℤ) : at180 (translateD k) = flip (bitAt k) := by
  let i : Fin 8 := ⟨(k%8).toNat,by omega⟩
  have hi : (i.val : ℤ) = k%8 := Int.toNat_of_nonneg (by omega)
  have red : (at180 Y)^k = (at180 Y)^i.val := by
    rw [← zpow_natCast,hi]
    exact zpow_eq_zpow_emod' k y_eight
  have bit : bitAt k = bitAt i.val := by unfold bitAt; rw [hi]; congr 3; omega
  have eq : at180 (translateD k) = at180 (Y^i.val * discrepancy * (Y^i.val)⁻¹) := by
    simp only [translateD,map_mul,map_inv,map_zpow,map_pow,red]
  rw [eq,bit]
  apply Equiv.ext
  intro p
  apply forget_inj
  rw [(shortShift i).sound,flip_step]
  exact (by decide +kernel : ∀ (j : Fin 8) (q : Raw), (shortShift j).step q = turn (bitAt j.val) q) i _

private theorem flip_pow (b : BitVec 4) (n : ℤ) : (flip b)^n = flip (if n%2 = 0 then 0 else b) := by
  have h : (flip b)^2 = 1 := by rw [pow_two,flip_mul,BitVec.xor_self]; exact flip_zero
  rw [zpow_eq_zpow_emod' n h]
  rcases (show n%2=0 ∨ n%2=1 by omega) with h0|h1
  · simp [h0]; exact flip_zero.symm
  · simp [h1]

private theorem product_read (xs : List (ℤ × ℤ)) : at180 (shiftProduct xs) = flip (shiftParity xs) := by
  induction xs with
  | nil => exact at180.map_one.trans flip_zero.symm
  | cons a xs ih =>
    rcases a with ⟨k,n⟩
    simp only [shiftProduct,shiftParity,map_mul,map_zpow,flip_shift,flip_pow,ih,flip_mul]

private def bitMatches (b : BitVec 4) : Prop := ∀ p : Sheet,
  turn b (readZ.step (readR.step (forget p))) = readE.step (turn b (readZ.step (forget p)))
private instance (b : BitVec 4) : Decidable (bitMatches b) := by unfold bitMatches; infer_instance

private theorem matches_iff (b : BitVec 4) : bitMatches b ↔ b = 7 ∨ b = 11 :=
  (by decide +kernel : ∀ m : BitVec 4, bitMatches m ↔ m = 7 ∨ m = 11) b

/-- This equivalence decides the 180-point test for all signed multiplicities and integer shifts. -/
theorem shift_test_iff (xs : List (ℤ × ℤ)) :
    at180 ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) = at180 e ↔
    shiftParity xs = 7 ∨ shiftParity xs = 11 := by
  rw [← matches_iff,map_mul,map_inv,mul_inv_eq_iff_eq_mul,map_mul,map_mul,product_read]
  have left (p : Sheet) : forget ((flip (shiftParity xs)*at180 trialWord*at180 r) p) = _ :=
    (by simp only [Equiv.Perm.mul_apply,flip_step,readZ.sound,readR.sound] :
      _ = turn (shiftParity xs) (readZ.step (readR.step (forget p))))
  have right (p : Sheet) : forget ((at180 e*(flip (shiftParity xs)*at180 trialWord)) p) = _ :=
    (by simp only [Equiv.Perm.mul_apply,readE.sound,flip_step,readZ.sound] :
      _ = readE.step (turn (shiftParity xs) (readZ.step (forget p))))
  constructor
  · intro h p
    rw [← left,← right,h]
  · intro h
    apply Equiv.ext
    intro p
    exact forget_inj ((left p).trans ((h p).trans (right p).symm))

open Lean in
run_cmd do
  for n in [``trial_fails,``trial_fails_after_insertions,``necessary_at_180,``keeps_previous_trial,
      ``corrected_in_metabelian_images,``corrected_at_180,``first_write_survives,``shift_test_iff] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicTrial
