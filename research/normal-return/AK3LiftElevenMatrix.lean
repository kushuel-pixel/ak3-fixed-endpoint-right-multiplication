import AK3LiftOppositePair

/-! A matrix certificate for the last exterior sum modulo eleven.
Rows over ℤ/11 are packed in base 4096. Even an unreduced dot product
has size at most 35 · 10², so addition of scaled rows has no carries. -/
namespace AK3.Lift.ElevenCertificate

open DeepReturn MiddleWord SingleCorrection

private abbrev I := Fin 35
private abbrev M := Matrix I I (ZMod 11)
private abbrev Grid := Vector ℕ 35
private abbrev base : ℕ := 4096

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * pack n (fun j => f (j+1))

private def digit (v j : ℕ) := v / base^j % base
private def entry (v j : ℕ) := digit v j % 11

private theorem digit_pack {n : ℕ} (f : ℕ → ℕ) (h : ∀ j < n, f j < base)
    (j : ℕ) (hj : j < n) : digit (pack n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    cases j with
    | zero => simp [digit, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul, pack, Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun t => f (t+1)) (fun t ht => h (t+1) (by omega)) j (by omega)

private theorem pack_sum (n : ℕ) (a : I → ℕ) (b : I → ℕ → ℕ) :
    ∑ k, a k * pack n (b k) = pack n (fun j => ∑ k, a k * b k j) := by
  induction n generalizing b with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, Nat.mul_add, Finset.sum_add_distrib]
    apply congrArg (_ + ·)
    calc
      _ = ∑ k, base * (a k * pack n (fun j => b k (j+1))) :=
        Finset.sum_congr rfl (fun k _ => Nat.mul_left_comm ..)
      _ = _ := by rw [← Finset.mul_sum, ih]

private def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem total_eq (n : ℕ) (f : ℕ → ℕ) :
    total n f = ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

private def read (a : Grid) : M := fun i j => (entry a[i.val] j.val : ℕ)

private def build (f : ℕ → ℕ → ℕ) : Grid :=
  Vector.ofFn fun i => pack 35 fun j => f i.val j % 11

private theorem read_build (f : ℕ → ℕ → ℕ) (i j : I) :
    read (build f) i j = (f i.val j.val : ℕ) := by
  simp only [read,build,Vector.getElem_ofFn,entry]
  rw [digit_pack _ (fun k _ => lt_trans (Nat.mod_lt _ (by decide : 0 < 11)) (by decide : 11 < base)) _ j.isLt,
    Nat.mod_mod]
  simp

private def atNat (v : Grid) (i : ℕ) := if h : i < 35 then v[i] else 0

@[simp] private theorem atNat_fin (v : Grid) (i : I) : atNat v i.val = v[i.val] := by
  simp [atNat,i.isLt]

private def productEntry (a b : Grid) : ℕ → ℕ → ℕ :=
  let raw : Grid := Vector.ofFn fun i =>
    total 35 fun k => entry a[i.val] k * atNat b k
  fun i j => digit (atNat raw i) j

private def prod (a b : Grid) := build (productEntry a b)

private theorem pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega), ih (f := fun j => f (j+1)) (g := fun j => g (j+1))
      (fun j hj => h (j+1) (by omega))]

private theorem read_prod (a b : Grid) (hb : ∃ f, b = build f) : read (prod a b) = read a * read b := by
  ext i j
  rw [Matrix.mul_apply,prod,read_build,productEntry]
  simp only [atNat_fin, Vector.getElem_ofFn, total_eq]
  have raw : (∑ k : I, entry a[i.val] k.val * b[k.val]) =
      pack 35 (fun j => ∑ k : I, entry a[i.val] k.val * entry b[k.val] j) := by
    rw [← pack_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (entry a[i.val] k.val * ·)
    obtain ⟨f,rfl⟩ := hb
    simp only [build,Vector.getElem_ofFn]
    apply pack_congr
    intro t ht
    rw [entry,digit_pack _ (fun l _ => lt_trans (Nat.mod_lt _ (by decide : 0 < 11))
      (by decide : 11 < base)) t ht,Nat.mod_mod]
  rw [raw]
  have bound (t : ℕ) : ∑ k : I, entry a[i.val] k.val * entry b[k.val] t < base := by
    calc
      _ ≤ ∑ _ : I, 100 := Finset.sum_le_sum (fun k _ => by
        have ha : entry a[i.val] k.val ≤ 10 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
        have hb : entry b[k.val] t ≤ 10 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
        exact Nat.mul_le_mul ha hb)
      _ < base := by decide
  rw [digit_pack _ (fun t _ => bound t) _ j.isLt, Nat.cast_sum]
  simp [read]

private def digit11 (v j : ℕ) := v / 11^j % 11

/-- Multiplication by z in the polynomial basis modulo z⁵ + 3z⁴ + 9z³ + 7z² + 9. -/
private def shift (v : ℕ) : ℕ :=
  let t := digit11 v 4
  (2*t%11) + 11*(digit11 v 0 + 11*((digit11 v 1 + 4*t)%11 +
    11*((digit11 v 2 + 2*t)%11 + 11*((digit11 v 3 + 8*t)%11))))

private def blockEntry (f : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  digit11 (shift^[j%5] (f (i/5) (j/5))) (i%5)

private def blocks (f : ℕ → ℕ → ℕ) : Grid := build (blockEntry f)
private theorem blocks_canonical (f) : ∃ g, blocks f = build g := ⟨blockEntry f,rfl⟩

private def diagonal (v : Array ℕ) := blocks fun i j => if i = j then v[i]! else 0
private def mx := diagonal #[1,98472,85576,74988,156234,6,1]
private def mxInv := diagonal #[1,11,56703,94191,41174,2,1]

private def my : Grid := blocks fun i j => (#[
  #[1, 1, 125330, 4736, 97570, 105171, 47917],
  #[0, 79319, 1, 50523, 25775, 91727, 97924],
  #[0, 0, 73591, 1, 113193, 154106, 135869],
  #[0, 0, 0, 94739, 1, 40875, 109788],
  #[0, 0, 0, 0, 161037, 1, 87514],
  #[0, 0, 0, 0, 0, 5, 1],
  #[0, 0, 0, 0, 0, 0, 1]][i]! : Array ℕ)[j]!

private def myInv : Grid := blocks fun i j => (#[
  #[1, 2888, 88592, 16308, 94587, 36285, 74015],
  #[0, 13216, 43585, 18923, 16344, 83220, 51832],
  #[0, 0, 154143, 133576, 152376, 12139, 50440],
  #[0, 0, 0, 103170, 88168, 29269, 39942],
  #[0, 0, 0, 0, 137694, 114205, 137796],
  #[0, 0, 0, 0, 0, 9, 2],
  #[0, 0, 0, 0, 0, 0, 1]][i]! : Array ℕ)[j]!

private def idGrid := build fun i j => if i = j then 1 else 0

private theorem read_id : read idGrid = 1 := by
  ext i j
  rw [idGrid,read_build,Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h, show i.val ≠ j.val from fun e => h (Fin.ext e)]

set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

private theorem x_left : prod mx mxInv = idGrid := by decide +kernel
private theorem x_right : prod mxInv mx = idGrid := by decide +kernel
private theorem y_left : prod my myInv = idGrid := by decide +kernel
private theorem y_right : prod myInv my = idGrid := by decide +kernel
set_option maxHeartbeats 300000

@[ext] private structure Table where
  rows : Grid
  canonical : ∃ f, rows = build f

private def Table.mat (a : Table) : M := read a.rows

private theorem Table.injective : Function.Injective Table.mat := by
  rintro ⟨a, f, rfl⟩ ⟨b, g, rfl⟩ h
  apply Table.ext
  apply Vector.ext
  intro i hi
  simp only [build,Vector.getElem_ofFn]
  apply pack_congr
  intro j hj
  have eq := congrArg (fun m : M => m ⟨i,hi⟩ ⟨j,hj⟩) h
  change read (build f) ⟨i,hi⟩ ⟨j,hj⟩ = read (build g) ⟨i,hi⟩ ⟨j,hj⟩ at eq
  simp only [read_build] at eq
  exact congrArg ZMod.val eq

private def Table.from (f : ℕ → ℕ → ℕ) : Table := ⟨build f, f, rfl⟩

private instance : Mul Table := ⟨fun a b => Table.from (productEntry a.rows b.rows)⟩
private instance : One Table := ⟨Table.from (fun i j => if i = j then 1 else 0)⟩
@[simp] private theorem mat_mul (a b : Table) : (a*b).mat = a.mat*b.mat := read_prod a.rows b.rows b.canonical
@[simp] private theorem mat_one : (1 : Table).mat = 1 := read_id

private instance : Semigroup Table where
  mul_assoc a b c := Table.injective (by simp only [mat_mul, mul_assoc])

private instance : Monoid Table where
  one_mul a := Table.injective (by simp only [mat_mul,mat_one,one_mul])
  mul_one a := Table.injective (by simp only [mat_mul,mat_one,mul_one])
  npow := npowBinRec
  npow_zero := npowBinRec_zero
  npow_succ := npowBinRec_succ

private instance (a b : Table) : Decidable (a = b) :=
  decidable_of_iff (a.rows = b.rows) ⟨fun h => Table.injective (congrArg read h),fun h => h ▸ rfl⟩

private def matHom : Table →* M where
  toFun := Table.mat
  map_one' := mat_one
  map_mul' := mat_mul

private def asUnit (a ai : Grid) (ha : ∃ f, a = build f) (hi : ∃ f, ai = build f)
    (hl : prod a ai = idGrid) (hr : prod ai a = idGrid) : Tableˣ where
  val := ⟨a, ha⟩
  inv := ⟨ai, hi⟩
  val_inv := Table.injective (congrArg read hl)
  inv_val := Table.injective (congrArg read hr)

private def ux := asUnit mx mxInv (blocks_canonical _) (blocks_canonical _) x_left x_right
private def uy := asUnit my myInv (blocks_canonical _) (blocks_canonical _) y_left y_right

private def rep : F →* Tableˣ := FreeGroup.lift fun i => if i = 0 then ux else uy

private def blockTable (f : ℕ → ℕ → ℕ) : Table := Table.from (blockEntry f)

/-- Only the first block row of P and last block column of Q can be nonzero. -/
private def row := blockTable fun i j => if i = 0 then #[1,110,64628,136183,147998,91811,0][j]! else 0
private def col := blockTable fun i j => if j = 6 then #[0,47658,298,34770,39507,0,1][i]! else 0
private def rCorner := blockTable fun i j => if i = 0 ∧ j = 6 then 20518 else 0
private def eCorner := blockTable fun i j => if i = 0 ∧ j = 6 then 89059 else 0

private def plus (a b : Table) := Table.from fun i j => entry (atNat a.rows i) j + entry (atNat b.rows i) j
private theorem mat_plus (a b : Table) : (plus a b).mat = a.mat + b.mat := by
  ext i j
  change read (build (fun k l => entry (atNat a.rows k) l + entry (atNat b.rows k) l)) i j = read a.rows i j + read b.rows i j
  rw [read_build]
  simp only [atNat_fin, Nat.cast_add, read]

private def img : F →* M := matHom.comp ((Units.coeHom Table).comp rep)

-- These two intermediate matrices bound the size of individual kernel computations.
private def rTable := blockTable fun i j => (#[
    #[1, 134407, 8758, 153838, 102649, 102191, 97828],
    #[0, 98472, 88229, 46186, 138775, 152878, 15601],
    #[0, 0, 85576, 141071, 9379, 129622, 127125],
    #[0, 0, 0, 74988, 148373, 103122, 64871],
    #[0, 0, 0, 0, 156234, 147051, 82607],
    #[0, 0, 0, 0, 0, 6, 0],
    #[0, 0, 0, 0, 0, 0, 1]][i]! : Array ℕ)[j]!

private def aTable := blockTable fun i j => (#[
    #[1, 11238, 82266, 122584, 97492, 139196, 109381],
    #[0, 1, 145884, 156217, 22173, 130836, 65578],
    #[0, 0, 1, 123515, 150657, 125185, 147203],
    #[0, 0, 0, 1, 93957, 53332, 119052],
    #[0, 0, 0, 0, 1, 144051, 31557],
    #[0, 0, 0, 0, 0, 1, 0],
    #[0, 0, 0, 0, 0, 0, 1]][i]! : Array ℕ)[j]!


/-- Check the input words before using their matrices in the longer power relations. -/
private theorem readR : (rep r).val = rTable := by decide +kernel

private theorem readA : (rep dx).val = aTable := by
  change (rep (X * r * X⁻¹ * r⁻¹)).val = aTable
  simp only [map_mul, map_inv, Units.val_mul,readR]
  decide +kernel

private theorem period : (rep dx)^11 = 1 := by
  apply Units.ext
  change (rep dx).val^11 = 1
  rw [readA]
  decide +kernel

private theorem anchor : rep (powerCandidate 6) * rep dx = 1 := by
  apply Units.ext
  simp only [powerCandidate,map_mul,map_zpow,Units.val_mul,readA]
  change (rep f).val * (rep r).val^6 * aTable = 1
  rw [readR]
  decide +kernel

private theorem rq : img r * col.mat = col.mat + rCorner.mat := by
  have h : (rep r).val * col = plus col rCorner := by rw [readR]; decide +kernel
  exact (mat_mul ..).symm.trans ((congrArg Table.mat h).trans (mat_plus ..))

private theorem pe : row.mat * img e = row.mat + eCorner.mat := by
  have h : row * (rep e).val = plus row eCorner := by decide +kernel
  exact (mat_mul ..).symm.trans ((congrArg Table.mat h).trans (mat_plus ..))

private theorem distinct : row.mat * rCorner.mat ≠ eCorner.mat * col.mat := by
  intro h
  have eq : row * rCorner = eCorner * col := Table.injective (by simpa only [mat_mul] using h)
  exact (by decide +kernel : row * rCorner ≠ eCorner * col) eq

/-- Every word fixes the column defect on the left and the row defect on the right. -/
private theorem fixed (g : F) :
    img g * rCorner.mat = rCorner.mat ∧ eCorner.mat * img g = eCorner.mat := by
  induction g using FreeGroup.induction_on with
  | one => simp only [map_one, one_mul, mul_one, and_self]
  | of i =>
    have hx : (rep (FreeGroup.of i)).val * rCorner = rCorner ∧
        eCorner * (rep (FreeGroup.of i)).val = eCorner := by fin_cases i <;> decide +kernel
    exact ⟨(mat_mul ..).symm.trans (congrArg Table.mat hx.1),
      (mat_mul ..).symm.trans (congrArg Table.mat hx.2)⟩
  | inv_of i h =>
    let v : F := FreeGroup.of i
    have left : img v⁻¹ * img v = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have right : img v * img v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact ⟨calc
      img v⁻¹ * rCorner.mat = img v⁻¹ * (img v * rCorner.mat) := congrArg _ h.1.symm
      _ = rCorner.mat := by rw [← mul_assoc,left,one_mul], calc
      eCorner.mat * img v⁻¹ = (eCorner.mat * img v) * img v⁻¹ := congrArg (· * _) h.2.symm
      _ = eCorner.mat := by rw [mul_assoc,right,mul_one]⟩
  | mul a b ha hb => exact ⟨by rw [map_mul,mul_assoc,hb.1,ha.1],
      by rw [map_mul,← mul_assoc,ha.2,hb.2]⟩

/-- In the image group, H R = E H would give P H (R Q) = (P E) H Q.
The common term cancels, forcing the unequal corner blocks to coincide. -/
private theorem apart : ¬ IsConj (rep.rangeRestrict r) (rep.rangeRestrict e) := by
  intro conj
  obtain ⟨w,hw⟩ := isConj_iff.mp conj
  have we : w * rep.rangeRestrict r = rep.rangeRestrict e * w := by rw [← hw]; group
  obtain ⟨g,hg⟩ := w.property
  have comm := congrArg (fun v : rep.range => matHom ((v.val : Tableˣ) : Table)) we
  change matHom (w.val.val * (rep r).val) = matHom ((rep e).val * w.val.val) at comm
  rw [← hg,map_mul,map_mul] at comm
  change img g * img r = img e * img g at comm
  have h := congrArg (fun v : M => row.mat * (v * col.mat)) comm
  change row.mat * ((img g * img r) * col.mat) = row.mat * ((img e * img g) * col.mat) at h
  rw [mul_assoc (img g),mul_assoc (img e),← mul_assoc row.mat (img e),rq,pe,
    mul_add,mul_add,add_mul,(fixed g).1,← mul_assoc eCorner.mat,(fixed g).2] at h
  exact distinct (add_left_cancel h)

/-- A finite matrix image on which both relations vanish and the endpoints are not conjugate. -/
theorem witness : ∃ (G : Type) (_ : Group G) (φ : F →* G),
    (φ dx)^11 = 1 ∧ φ (powerCandidate 6) * φ dx = 1 ∧ ¬ IsConj (φ r) (φ e) :=
  ⟨rep.range, inferInstance, rep.rangeRestrict, Subtype.ext period, Subtype.ext anchor, apart⟩

end AK3.Lift.ElevenCertificate
