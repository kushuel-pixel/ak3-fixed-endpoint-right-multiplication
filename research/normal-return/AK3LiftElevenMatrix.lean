import AK3LiftPackedMatrix

/-! A matrix certificate for the last exterior sum modulo eleven.
The 7 × 7 matrices over the degree-five extension are expanded over ℤ/11. -/
namespace AK3.Lift.ElevenCertificate

open DeepReturn MiddleWord SingleCorrection PackedMatrix

private abbrev M := Matrix (Fin 35) (Fin 35) (ZMod 11)
private abbrev T := Table 35 11
private instance : Fact (11 < base) := ⟨by decide⟩
private instance : Fact (35 * (11 * 11) < base) := ⟨by decide⟩

private def digit11 (v j : ℕ) := v / 11^j % 11

/-- Multiplication by z in the polynomial basis modulo z⁵ + 3z⁴ + 9z³ + 7z² + 9. -/
private def shift (v : ℕ) : ℕ :=
  let t := digit11 v 4
  (2*t%11) + 11*(digit11 v 0 + 11*((digit11 v 1 + 4*t)%11 +
    11*((digit11 v 2 + 2*t)%11 + 11*((digit11 v 3 + 8*t)%11))))

private def blockEntry (f : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  digit11 (shift^[j%5] (f (i/5) (j/5))) (i%5)

private def blocks (f : ℕ → ℕ → ℕ) : Grid 35 := build 35 11 (blockEntry f)
private theorem blocks_canonical (f) : ∃ g, blocks f = build 35 11 g := ⟨blockEntry f,rfl⟩

private def diagonal (v : Array ℕ) := blocks fun i j => if i = j then v[i]! else 0
private def mx := diagonal #[1,98472,85576,74988,156234,6,1]
private def mxInv := diagonal #[1,11,56703,94191,41174,2,1]

private def my : Grid 35 := blocks fun i j => (#[
  #[1, 1, 125330, 4736, 97570, 105171, 47917],
  #[0, 79319, 1, 50523, 25775, 91727, 97924],
  #[0, 0, 73591, 1, 113193, 154106, 135869],
  #[0, 0, 0, 94739, 1, 40875, 109788],
  #[0, 0, 0, 0, 161037, 1, 87514],
  #[0, 0, 0, 0, 0, 5, 1],
  #[0, 0, 0, 0, 0, 0, 1]][i]! : Array ℕ)[j]!

private def myInv : Grid 35 := blocks fun i j => (#[
  #[1, 2888, 88592, 16308, 94587, 36285, 74015],
  #[0, 13216, 43585, 18923, 16344, 83220, 51832],
  #[0, 0, 154143, 133576, 152376, 12139, 50440],
  #[0, 0, 0, 103170, 88168, 29269, 39942],
  #[0, 0, 0, 0, 137694, 114205, 137796],
  #[0, 0, 0, 0, 0, 9, 2],
  #[0, 0, 0, 0, 0, 0, 1]][i]! : Array ℕ)[j]!

set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

private theorem x_left : prod 11 mx mxInv = idGrid 35 11 := by decide +kernel
private theorem x_right : prod 11 mxInv mx = idGrid 35 11 := by decide +kernel
private theorem y_left : prod 11 my myInv = idGrid 35 11 := by decide +kernel
private theorem y_right : prod 11 myInv my = idGrid 35 11 := by decide +kernel
set_option maxHeartbeats 300000

private def ux := asUnit mx mxInv (blocks_canonical _) (blocks_canonical _) x_left x_right
private def uy := asUnit my myInv (blocks_canonical _) (blocks_canonical _) y_left y_right

private def rep : F →* Tˣ := FreeGroup.lift fun i => if i = 0 then ux else uy

private def blockTable (f : ℕ → ℕ → ℕ) : T := Table.from 35 11 (blockEntry f)

/-- Only the first block row of P and last block column of Q can be nonzero. -/
private def row := blockTable fun i j => if i = 0 then #[1,110,64628,136183,147998,91811,0][j]! else 0
private def col := blockTable fun i j => if j = 6 then #[0,47658,298,34770,39507,0,1][i]! else 0
private def rCorner := blockTable fun i j => if i = 0 ∧ j = 6 then 20518 else 0
private def eCorner := blockTable fun i j => if i = 0 ∧ j = 6 then 89059 else 0

private def plus (a b : T) := Table.from 35 11 fun i j => entry 11 (atNat a.rows i) j + entry 11 (atNat b.rows i) j
private theorem mat_plus (a b : T) : (plus a b).mat = a.mat + b.mat := by
  ext i j
  change read 11 (build 35 11 (fun k l => entry 11 (atNat a.rows k) l + entry 11 (atNat b.rows k) l)) i j = read 11 a.rows i j + read 11 b.rows i j
  rw [read_build]
  simp only [atNat_fin, Nat.cast_add, PackedMatrix.read]

private def img : F →* M := (matHom (n := 35) (p := 11)).comp ((Units.coeHom T).comp rep)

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
  have comm := congrArg (fun v : rep.range => matHom ((v.val : Tˣ) : T)) we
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
