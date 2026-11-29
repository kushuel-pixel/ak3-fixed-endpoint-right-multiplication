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

open Lean in
run_cmd do
  for n in [``trial_fails,``trial_fails_after_insertions,``necessary_at_180,``keeps_previous_trial,
      ``corrected_in_metabelian_images,``corrected_at_180,``first_write_survives] do
    let axs ← collectAxioms n
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicTrial
