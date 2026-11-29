import AK3LiftPackedMatrix
import Mathlib.Tactic.Eval

/-! Upper triangular certificates for exterior sums modulo seventeen.
A field coefficient is recorded by its polynomial coefficients in base 17.
The kernel uses its multiplication matrix on the polynomial basis. -/
namespace AK3.Lift.SeventeenCertificate

open DeepReturn MiddleWord SingleCorrection PackedMatrix

private instance : Fact (17 < base) := ⟨by decide⟩

private def coeff (v j : ℕ) := v / 17^j % 17

/-- Multiply by z, substituting the listed coefficients for its highest power. -/
private def shift (relation : Array ℕ) (v : ℕ) :=
  let lead := coeff v (relation.size-1)
  (List.range relation.size).foldr (fun i acc =>
    ((if i = 0 then 0 else coeff v (i-1)) + lead * relation[i]!) % 17 + 17*acc) 0

private def blocks (dim : ℕ) (relation : Array ℕ) (f : ℕ → ℕ → ℕ) : Table dim 17 :=
  let k := relation.size
  Table.from dim 17 fun i j =>
    coeff ((shift relation)^[j%k] (f (i/k) (j/k))) (i%k)

private def diagonal (dim : ℕ) (rel diag : Array ℕ) (corner : ℕ) :=
  blocks dim rel fun i j => if i = j then diag[i]! else if i = 0 ∧ j+1 = diag.size then corner else 0

private def upper (dim : ℕ) (rel : Array ℕ) (rows : Array (Array ℕ)) :=
  blocks dim rel fun i j => if i ≤ j then (rows[i]! : Array ℕ)[j-i]! else 0

/-- Expand the field entries only once and keep the rows as kernel numerals. -/
private def packed (n : ℕ) (a : Array ℕ) : Table n 17 :=
  Table.from n 17 fun i j => entry 17 a[i]! j

private abbrev Witness (d : ℕ) := ∃ (G : Type) (_ : Group G) (φ : F →* G),
  (φ dx)^17 = 1 ∧ φ (powerCandidate 6) * (φ dx)^d = 1 ∧ ¬ IsConj (φ r) (φ e)

private def action {G : Type} [Group G] (x y : G) : F →* G :=
  FreeGroup.lift fun i => if i = 0 then x else y

/-- Check short products in the matrix monoid, then transport the readings to the group of units. -/
private theorem of_readings {T : Type} [Monoid T] (x y : Tˣ) (R E A : T) (d N : ℕ)
    (hr : ((action x y) r).val = R) (he : ((action x y) e).val = E)
    (ha : A * R * x.val = x.val * R)
    (period : A^17 = 1) (anchor : ((action x y) f).val * R^6 * A^d = 1)
    (rp : R^N = 1) (ep : E^N ≠ 1) : Witness d := by
  let φ := action x y
  have hx : φ X = x := by simp [φ, action, Verify.x]
  have rel : φ dx * φ r * x = x * φ r := by
    change φ (X*r*X⁻¹*r⁻¹) * φ r * x = x * φ r
    simp only [map_mul,map_inv,hx]
    group
  have hA : (φ dx).val = A := by
    have h := congrArg Units.val rel
    change (φ dx).val * (φ r).val * x.val = x.val * (φ r).val at h
    have eq : (φ dx).val * ((φ r)*x).val = A * ((φ r)*x).val := by
      simpa only [Units.val_mul, ← mul_assoc] using h.trans (by simpa only [φ,hr] using ha.symm)
    exact ((φ r)*x).isUnit.mul_left_inj.mp eq
  refine ⟨Tˣ,inferInstance,φ,Units.ext ?_,Units.ext ?_,?_⟩
  · simpa only [Units.val_pow_eq_pow_val, hA, Units.val_one] using period
  · change (φ (f*r^(6 : ℤ))).val * ((φ dx)^d).val = 1
    rw [map_mul,map_zpow]
    change (φ f).val * (φ r).val^6 * (φ dx).val^d = 1
    simpa only [hA,φ,hr] using anchor
  · intro conj
    have rN : (φ r)^N = 1 := Units.ext (by change (φ r).val^N = 1; simpa only [φ,hr] using rp)
    have eN := isConj_one_right.mp (rN ▸ conj.pow N)
    apply ep
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,φ,he] using congrArg Units.val eN

/-- Successive squares for a binary power, written from its most significant bit. -/
private def ladder [Monoid T] (a : T) (bits : List Bool) (v : T) : List T :=
  match bits with
  | [] => []
  | b :: bs =>
    let next := if b then v*v*a else v*v
    next :: ladder a bs next

private def exponent (bits : List Bool) (k : ℕ) : ℕ :=
  bits.foldl (fun n b => 2*n + b.toNat) k

private def checkLadder [Monoid T] [DecidableEq T] (a : T) (bits : List Bool)
    (w : ℕ → T) (i : ℕ) : Bool :=
  match bits with
  | [] => true
  | b :: bs => decide (w (i+1) = if b then w i * w i * a else w i * w i) &&
      checkLadder a bs w (i+1)

private theorem ladder_sound [Monoid T] [DecidableEq T] (a : T) (bits : List Bool)
    (w : ℕ → T) (i k : ℕ) (start : w i = a^k) (ok : checkLadder a bits w i = true) :
    w (i+bits.length) = a^(exponent bits k) := by
  induction bits generalizing i k with
  | nil => simpa [exponent] using start
  | cons b bs ih =>
    simp only [checkLadder,Bool.and_eq_true,decide_eq_true_eq] at ok
    have step : w (i+1) = a^(2*k + b.toNat) := by
      rw [ok.1,start]
      cases b <;> simp [two_mul,pow_add,mul_assoc]
    simpa [exponent, Nat.add_assoc, Nat.add_comm 1] using ih (i+1) _ step ok.2

private def powerRows {n : ℕ} [Fact (n * (17 * 17) < base)] (a : Table n 17) (bits : List Bool) :=
  ((1 :: ladder a bits 1).map fun m => m.rows.toArray).toArray

private def getRows (n : ℕ) (rows : Array (Array ℕ)) (i : ℕ) : Table n 17 :=
  packed n rows[i]!

private theorem checked_power {n : ℕ} [Fact (n * (17 * 17) < base)]
    (a : Table n 17) (bits : List Bool) (rows : Array (Array ℕ))
    (start : getRows n rows 0 = 1) (ok : checkLadder a bits (getRows n rows) 0 = true) :
    getRows n rows bits.length = a^(exponent bits 0) := by
  simpa only [Nat.zero_add] using
    ladder_sound a bits (getRows n rows) 0 0 (by simpa using start) ok

/-- Values proposed by multiplying the input matrices. Each equality used in the proof
is checked independently after these rows have been expanded to natural numerals. -/
private def readings {n : ℕ} [Fact (n * (17 * 17) < base)] (d : ℕ) (x xi y yi : Table n 17) :=
  let r := x*x*yi^5*xi*y^5
  let ri := yi^5*x*y^5*xi*xi
  let e := x*x*yi*xi*y
  let a := x*r*xi*ri
  let f := xi*y^3*x*yi^4
  #[x,xi,y,yi,r,e,a,x*r,f,r^6,a^d].map (fun t => t.rows.toArray)

private structure Values (n : ℕ) where
  x : Table n 17
  xi : Table n 17
  y : Table n 17
  yi : Table n 17
  r : Table n 17
  e : Table n 17
  a : Table n 17
  xr : Table n 17
  f : Table n 17
  r6 : Table n 17
  ad : Table n 17

private def values (n : ℕ) (rows : Array (Array ℕ)) : Values n :=
  let t (i : ℕ) := packed n rows[i]!
  ⟨t 0,t 1,t 2,t 3,t 4,t 5,t 6,t 7,t 8,t 9,t 10⟩

private abbrev Values.Inverses (v : Values n) :=
  v.x*v.xi = 1 ∧ v.xi*v.x = 1 ∧ v.y*v.yi = 1 ∧ v.yi*v.y = 1

variable {n : ℕ} [Fact (n * (17 * 17) < base)]

private def Values.ux (v : Values n) (h : v.Inverses) : (Table n 17)ˣ :=
  ⟨v.x,v.xi,h.1,h.2.1⟩

private def Values.uy (v : Values n) (h : v.Inverses) : (Table n 17)ˣ :=
  ⟨v.y,v.yi,h.2.2.1,h.2.2.2⟩

private abbrev Values.Words (v : Values n) (hu : v.Inverses) :=
  let φ := action (v.ux hu) (v.uy hu)
  (φ DeepReturn.r).val = v.r ∧ (φ DeepReturn.e).val = v.e ∧ (φ DeepReturn.f).val = v.f

private abbrev Values.Relations (v : Values n) (d : ℕ) :=
  v.a*v.r*v.x = v.xr ∧ v.x*v.r = v.xr ∧ v.a^17 = 1 ∧
  v.r^6 = v.r6 ∧ v.a^d = v.ad ∧ v.f*v.r6*v.ad = 1

private theorem Values.witness (v : Values n) (d : ℕ) (bits : List Bool)
    (hu : v.Inverses) (hw : v.Words hu) (hr : v.Relations d)
    (rr er : Array (Array ℕ))
    (rs : getRows n rr 0 = 1) (rc : checkLadder v.r bits (getRows n rr) 0 = true)
    (re : getRows n rr bits.length = 1)
    (es : getRows n er 0 = 1) (ec : checkLadder v.e bits (getRows n er) 0 = true)
    (ee : getRows n er bits.length ≠ 1) : Witness d := by
  obtain ⟨readR,readE,readF⟩ := hw
  obtain ⟨left,right,period,r6,ad,anchor⟩ := hr
  have rp := (checked_power v.r bits rr rs rc).symm.trans re
  have ep := checked_power v.e bits er es ec
  refine of_readings (v.ux hu) (v.uy hu) v.r v.e v.a d (exponent bits 0)
    readR readE (left.trans right.symm) period ?_ rp (fun eq => ee (ep.trans eq))
  simpa only [readF,r6,ad] using anchor

set_option maxRecDepth 48000
set_option maxHeartbeats 12000000

namespace Sum4

private instance : Fact (39 * (17 * 17) < base) := ⟨by decide⟩
private def rel := #[4, 5, 5]

private def x := diagonal 39 rel #[1, 3811, 1542, 993, 1864, 1463, 4158, 4800, 758, 4283, 4728, 4060, 1] 2504

private def xi := diagonal 39 rel #[1, 17, 289, 1534, 3964, 2834, 382, 44, 2059, 2916, 4274, 3641, 1] 2715

private def y := upper 39 rel #[
  #[1, 1, 4149, 1987, 2978, 1481, 1670, 753, 4754, 18, 2548, 1506, 3178],
  #[3032, 1, 856, 2026, 3127, 3867, 134, 2229, 4241, 4871, 3279, 1255],
  #[1826, 1, 436, 3779, 251, 3644, 1856, 4352, 727, 3844, 2591],
  #[1515, 1, 1234, 2686, 1649, 856, 184, 2534, 269, 4279],
  #[2947, 1, 180, 1438, 3605, 2721, 997, 4591, 898],
  #[2371, 1, 933, 2172, 3433, 2145, 1704, 1439],
  #[2687, 1, 4542, 3166, 1888, 209, 1735],
  #[3313, 1, 519, 1476, 1176, 2574],
  #[1582, 1, 255, 3558, 3468],
  #[505, 1, 4354, 85],
  #[706, 1, 222],
  #[1416, 1],
  #[1]]

private def yi := upper 39 rel #[
  #[1, 1834, 436, 3422, 2291, 631, 2142, 637, 661, 952, 2224, 1127, 3741],
  #[3385, 4364, 444, 1886, 4536, 337, 356, 2619, 697, 2094, 2507, 1721],
  #[1423, 2617, 2889, 2942, 1450, 1066, 3235, 3370, 3000, 1155, 1594],
  #[855, 1809, 1593, 1549, 374, 4650, 761, 2106, 2227, 685],
  #[2253, 1725, 1844, 698, 4215, 3637, 485, 2514, 3078],
  #[54, 3000, 2511, 3593, 2380, 3493, 2362, 2513],
  #[1849, 2659, 2461, 2710, 3168, 4744, 3235],
  #[3882, 3151, 750, 1549, 1111, 1623],
  #[4488, 3946, 3068, 1943, 2264],
  #[221, 3829, 2312, 867],
  #[3795, 68, 255],
  #[155, 151],
  #[1]]

private def v := values 39 (eval% readings 4 x xi y yi)
private def bits := (1228 : ℕ).bits.reverse
private def rr : Array (Array ℕ) := eval% powerRows v.r bits
private def er : Array (Array ℕ) := eval% powerRows v.e bits
private theorem inverses : v.Inverses := by decide +kernel
private theorem words : v.Words inverses := by decide +kernel
private theorem relations : v.Relations 4 := by decide +kernel

theorem witness : Witness 4 :=
  v.witness 4 bits inverses words relations rr er (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Sum4

namespace Sum7

private instance : Fact (48 * (17 * 17) < base) := ⟨by decide⟩
private def rel := #[10, 5, 12, 15]

private def x := diagonal 48 rel #[1, 9, 13, 15, 50270, 59167, 32945, 31965, 58034, 15681, 59368, 1] 83187

private def xi := diagonal 48 rel #[1, 2, 4, 8, 136, 2312, 37807, 71807, 10743, 54676, 72858, 1] 5553

private def y := upper 48 rel #[
  #[1, 1, 15, 12, 80587, 67451, 14898, 48931, 69780, 6837, 14719, 8435],
  #[4, 1, 8, 79534, 40823, 14906, 82619, 64633, 7542, 32146, 22751],
  #[16, 1, 77259, 64725, 73936, 77022, 71745, 66206, 6638, 70455],
  #[13, 1, 2921, 6370, 14056, 49642, 29543, 26511, 58546],
  #[55239, 1, 8521, 36129, 14088, 50196, 59397, 62036],
  #[76735, 1, 81223, 54585, 17505, 63327, 64331],
  #[53314, 1, 9786, 54157, 19127, 18147],
  #[57036, 1, 40947, 53657, 57105],
  #[76777, 1, 67461, 50137],
  #[78268, 1, 3139],
  #[21940, 1],
  #[1]]

private def yi := upper 48 rel #[
  #[1, 4, 2, 3, 58502, 5900, 62151, 11116, 60425, 60334, 47918, 34591],
  #[13, 13, 8, 63752, 46146, 27196, 2716, 74922, 71129, 47971, 36998],
  #[16, 4, 53608, 19700, 27978, 28318, 62936, 46291, 32784, 20488],
  #[4, 1605, 60263, 64477, 59512, 63115, 22621, 50948, 61775],
  #[912, 58600, 27767, 425, 45823, 21830, 16597, 65238],
  #[34992, 28839, 13037, 1832, 65706, 58850, 76874],
  #[73995, 54774, 40528, 29923, 37359, 38767],
  #[69976, 43317, 56698, 36956, 77078],
  #[81588, 2387, 41905, 75635],
  #[69985, 78675, 44345],
  #[1059, 4160],
  #[1]]

private def v := values 48 (eval% readings 7 x xi y yi)
private def bits := (83520 : ℕ).bits.reverse
private def rr : Array (Array ℕ) := eval% powerRows v.r bits
private def er : Array (Array ℕ) := eval% powerRows v.e bits
private theorem inverses : v.Inverses := by decide +kernel
private theorem words : v.Words inverses := by decide +kernel
private theorem relations : v.Relations 7 := by decide +kernel

theorem witness : Witness 7 :=
  v.witness 7 bits inverses words relations rr er (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Sum7

namespace Sum8

private instance : Fact (10 * (17 * 17) < base) := ⟨by decide⟩
private def rel := #[16]

private def x := diagonal 10 rel #[1, 16, 10, 2, 14, 13, 6, 8, 5, 1] 11

private def xi := diagonal 10 rel #[1, 16, 12, 9, 11, 4, 3, 15, 7, 1] 6

private def y := upper 10 rel #[
  #[1, 1, 0, 9, 0, 14, 8, 15, 16, 6],
  #[1, 1, 1, 7, 14, 4, 10, 4, 0],
  #[9, 1, 2, 11, 10, 13, 14, 1],
  #[13, 1, 4, 10, 12, 4, 6],
  #[15, 1, 8, 6, 11, 13],
  #[16, 1, 16, 7, 3],
  #[8, 1, 15, 11],
  #[4, 1, 13],
  #[2, 1],
  #[1]]

private def yi := upper 10 rel #[
  #[1, 16, 2, 11, 4, 2, 13, 10, 5, 15],
  #[1, 15, 4, 12, 3, 8, 11, 15, 9],
  #[2, 9, 15, 5, 11, 2, 14, 15],
  #[4, 2, 1, 12, 12, 9, 7],
  #[8, 8, 8, 5, 10, 15],
  #[16, 15, 13, 12, 14],
  #[15, 9, 2, 5],
  #[13, 2, 16],
  #[9, 8],
  #[1]]

private def v := values 10 (eval% readings 8 x xi y yi)
private def bits := (16 : ℕ).bits.reverse
private def rr : Array (Array ℕ) := eval% powerRows v.r bits
private def er : Array (Array ℕ) := eval% powerRows v.e bits
private theorem inverses : v.Inverses := by decide +kernel
private theorem words : v.Words inverses := by decide +kernel
private theorem relations : v.Relations 8 := by decide +kernel

theorem witness : Witness 8 :=
  v.witness 8 bits inverses words relations rr er (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Sum8

namespace Sum15

private instance : Fact (12 * (17 * 17) < base) := ⟨by decide⟩
private def rel := #[6, 0]

private def x := diagonal 12 rel #[1, 2, 102, 6, 17, 1] 24

private def xi := diagonal 12 rel #[1, 9, 153, 3, 51, 1] 282

private def y := upper 12 rel #[
  #[1, 1, 156, 101, 149, 141],
  #[13, 1, 7, 1, 11],
  #[11, 1, 16, 8],
  #[8, 1, 5],
  #[12, 1],
  #[1]]

private def yi := upper 12 rel #[
  #[1, 13, 184, 225, 163, 152],
  #[4, 12, 12, 11, 10],
  #[14, 11, 13, 7],
  #[15, 3, 7],
  #[10, 7],
  #[1]]

private def v := values 12 (eval% readings 15 x xi y yi)
private def bits := (32 : ℕ).bits.reverse
private def rr : Array (Array ℕ) := eval% powerRows v.r bits
private def er : Array (Array ℕ) := eval% powerRows v.e bits
private theorem inverses : v.Inverses := by decide +kernel
private theorem words : v.Words inverses := by decide +kernel
private theorem relations : v.Relations 15 := by decide +kernel

theorem witness : Witness 15 :=
  v.witness 15 bits inverses words relations rr er (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Sum15

namespace Sum16

private instance : Fact (44 * (17 * 17) < base) := ⟨by decide⟩
private def rel := #[3, 0, 7, 0]

private def x := diagonal 44 rel #[1, 4998, 3179, 187, 6, 44616, 64586, 80024, 33613, 83029, 1] 64417

private def xi := diagonal 44 rel #[1, 59211, 4631, 78727, 3, 17955, 80966, 18324, 60869, 35537, 1] 24323

private def y := upper 44 rel #[
  #[1, 1, 2326, 78986, 37121, 11752, 62334, 69781, 70745, 13371, 22302],
  #[1448, 1, 4818, 76900, 79365, 28153, 23700, 42250, 48787, 1352],
  #[305, 1, 60482, 61404, 53840, 40921, 17175, 32906, 36416],
  #[2327, 1, 13175, 12710, 81613, 9254, 48907, 27382],
  #[8, 1, 15449, 32232, 10081, 21032, 80581],
  #[61760, 1, 71737, 19914, 56589, 44532],
  #[58197, 1, 41729, 20286, 66066],
  #[40953, 1, 55023, 70006],
  #[70859, 1, 61456],
  #[19197, 1],
  #[1]]

private def yi := upper 44 rel #[
  #[1, 295, 2906, 64395, 48916, 50458, 37488, 2000, 41064, 34764, 75355],
  #[4635, 4048, 82761, 49404, 63170, 23645, 50936, 10778, 72404, 30761],
  #[583, 3771, 67878, 15458, 57997, 26878, 15464, 15505, 51162],
  #[2899, 868, 77635, 28426, 78743, 8289, 2463, 83305],
  #[15, 61456, 77979, 3945, 10239, 18101, 77592],
  #[30881, 77979, 3325, 20338, 20788, 3238],
  #[55023, 43186, 66528, 3014, 1729],
  #[80750, 81459, 1100, 4756],
  #[26508, 7973, 42976],
  #[39102, 49638],
  #[1]]

private def v := values 44 (eval% readings 16 x xi y yi)
private def bits := (83520 : ℕ).bits.reverse
private def rr : Array (Array ℕ) := eval% powerRows v.r bits
private def er : Array (Array ℕ) := eval% powerRows v.e bits
private theorem inverses : v.Inverses := by decide +kernel
private theorem words : v.Words inverses := by decide +kernel
private theorem relations : v.Relations 16 := by decide +kernel

theorem witness : Witness 16 :=
  v.witness 16 bits inverses words relations rr er (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Sum16

/-- Exterior sums with upper triangular witnesses, indexed in increasing order. -/
def exterior : Fin 5 → Fin 17 := ![4,7,8,15,16]

/-- In the indicated residue the anchor and period vanish, and the endpoints are not conjugate. -/
theorem witness (k : Fin 5) : ∃ (G : Type) (_ : Group G) (φ : F →* G),
    (φ dx)^17 = 1 ∧ φ (powerCandidate 6) * (φ dx)^(exterior k).val = 1 ∧
    ¬ IsConj (φ r) (φ e) := by
  fin_cases k
  · exact Sum4.witness
  · exact Sum7.witness
  · exact Sum8.witness
  · exact Sum15.witness
  · exact Sum16.witness

end AK3.Lift.SeventeenCertificate
