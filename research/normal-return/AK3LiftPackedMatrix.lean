import AK3LiftOppositePair

/-! Matrices with rows packed as base-65536 integers. The digit bound keeps the
unreduced entries of a matrix product in separate digits. -/
namespace AK3.Lift.PackedMatrix

abbrev Grid (n : ℕ) := Vector ℕ n
abbrev base : ℕ := 65536

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * pack n (fun j => f (j+1))

def digit (v j : ℕ) := v / base^j % base
def entry (p v j : ℕ) := digit v j % p

theorem digit_pack {n : ℕ} (f : ℕ → ℕ) (h : ∀ j < n, f j < base)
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

theorem pack_sum (n : ℕ) (a : Fin m → ℕ) (b : Fin m → ℕ → ℕ) :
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

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_eq (n : ℕ) (f : ℕ → ℕ) :
    total n f = ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

def read (p : ℕ) (a : Grid n) : Matrix (Fin n) (Fin n) (ZMod p) := fun i j => (entry p a[i.val] j.val : ℕ)

def build (n p : ℕ) (f : ℕ → ℕ → ℕ) : Grid n :=
  Vector.ofFn fun i => pack n fun j => f i.val j % p

theorem read_build {n p : ℕ} [NeZero p] [Fact (p < base)] (f : ℕ → ℕ → ℕ) (i j : Fin n) :
    read p (build n p f) i j = (f i.val j.val : ℕ) := by
  simp only [read,build,Vector.getElem_ofFn,entry]
  rw [digit_pack _ (fun k _ => lt_trans (Nat.mod_lt _ (Nat.pos_of_neZero p)) (Fact.out : p < base)) _ j.isLt,
    Nat.mod_mod]
  simp

def atNat (v : Grid n) (i : ℕ) := if h : i < n then v[i] else 0

@[simp] theorem atNat_fin (v : Grid n) (i : Fin n) : atNat v i.val = v[i.val] := by
  simp [atNat,i.isLt]

def productEntry (p : ℕ) (a b : Grid n) : ℕ → ℕ → ℕ :=
  let raw : Grid n := Vector.ofFn fun i =>
    total n fun k => entry p a[i.val] k * atNat b k
  fun i j => digit (atNat raw i) j

def prod (p : ℕ) (a b : Grid n) := build n p (productEntry p a b)

theorem pack_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega), ih (f := fun j => f (j+1)) (g := fun j => g (j+1))
      (fun j hj => h (j+1) (by omega))]

/-- Reduce a packed row one digit at a time, from its least significant digit. -/
private def reduceRow (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => v % base % p + base * reduceRow p n (v/base)

private theorem reduceRow_eq (p n v : ℕ) :
    reduceRow p n v = pack n (fun j => entry p v j) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [reduceRow,pack,ih,entry,digit,pow_zero,Nat.div_one]
    congr 2
    apply pack_congr
    intro j _
    rw [Nat.div_div_eq_div_mul,pow_succ']

/-- Form each unreduced row once before reducing all its entries. -/
private def fastProduct (p : ℕ) (a b : Grid n) : Grid n :=
  Vector.ofFn fun i => reduceRow p n (total n fun k => entry p a[i.val] k * atNat b k)

private theorem fastProduct_eq (p : ℕ) (a b : Grid n) : fastProduct p a b = prod p a b := by
  apply Vector.ext
  intro i hi
  simp [fastProduct,reduceRow_eq,prod,build,productEntry,atNat,entry]

/-- Native generation of certificate data uses the row-wise implementation.
Kernel reduction keeps the product expressed in independent matrix entries. -/
@[csimp] private theorem prod_eq_fast : @prod = @fastProduct := by
  funext n p a b
  exact (fastProduct_eq p a b).symm

theorem read_prod {n p : ℕ} [NeZero p] [Fact (p < base)] [Fact (n * (p * p) < base)]
    (a b : Grid n) (hb : ∃ f, b = build n p f) : read p (prod p a b) = read p a * read p b := by
  ext i j
  rw [Matrix.mul_apply,prod,read_build,productEntry]
  simp only [atNat_fin, Vector.getElem_ofFn, total_eq]
  have raw : (∑ k : Fin n, entry p a[i.val] k.val * b[k.val]) =
      pack n (fun j => ∑ k : Fin n, entry p a[i.val] k.val * entry p b[k.val] j) := by
    rw [← pack_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg (entry p a[i.val] k.val * ·)
    obtain ⟨f,rfl⟩ := hb
    simp only [build,Vector.getElem_ofFn]
    apply pack_congr
    intro t ht
    rw [entry,digit_pack _ (fun l _ => lt_trans (Nat.mod_lt _ (Nat.pos_of_neZero p))
      (Fact.out : p < base)) t ht,Nat.mod_mod]
  rw [raw]
  have bound (t : ℕ) : ∑ k : Fin n, entry p a[i.val] k.val * entry p b[k.val] t < base := by
    calc
      _ ≤ ∑ _ : Fin n, p * p := Finset.sum_le_sum (fun k _ => by
        have ha : entry p a[i.val] k.val ≤ p := (Nat.mod_lt _ (Nat.pos_of_neZero p)).le
        have hb : entry p b[k.val] t ≤ p := (Nat.mod_lt _ (Nat.pos_of_neZero p)).le
        exact Nat.mul_le_mul ha hb)
      _ < base := by simpa using (Fact.out : n * (p * p) < base)
  rw [digit_pack _ (fun t _ => bound t) _ j.isLt, Nat.cast_sum]
  simp [read]

def idGrid (n p : ℕ) := build n p fun i j => if i = j then 1 else 0

theorem read_id {n p : ℕ} [NeZero p] [Fact (p < base)] : read p (idGrid n p) = 1 := by
  ext i j
  rw [idGrid,read_build,Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h, show i.val ≠ j.val from fun e => h (Fin.ext e)]

@[ext] structure Table (n p : ℕ) where
  rows : Grid n
  canonical : ∃ f, rows = build n p f

variable {n p : ℕ} [NeZero p] [Fact (p < base)]

def Table.mat (a : Table n p) : Matrix (Fin n) (Fin n) (ZMod p) := read p a.rows

theorem Table.injective : Function.Injective (@Table.mat n p) := by
  rintro ⟨a, f, rfl⟩ ⟨b, g, rfl⟩ h
  apply Table.ext
  apply Vector.ext
  intro i hi
  simp only [build,Vector.getElem_ofFn]
  apply pack_congr
  intro j hj
  have eq := congrArg (fun m : Matrix (Fin n) (Fin n) (ZMod p) => m ⟨i,hi⟩ ⟨j,hj⟩) h
  change read p (build n p f) ⟨i,hi⟩ ⟨j,hj⟩ = read p (build n p g) ⟨i,hi⟩ ⟨j,hj⟩ at eq
  simp only [read_build] at eq
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

def Table.from (n p : ℕ) (f : ℕ → ℕ → ℕ) : Table n p := ⟨build n p f, f, rfl⟩

instance : Mul (Table n p) := ⟨fun a b =>
  ⟨prod p a.rows b.rows, productEntry p a.rows b.rows, rfl⟩⟩
instance : One (Table n p) := ⟨Table.from n p (fun i j => if i = j then 1 else 0)⟩

variable [Fact (n * (p * p) < base)]

@[simp] theorem mat_mul (a b : Table n p) : (a*b).mat = a.mat*b.mat :=
  read_prod a.rows b.rows b.canonical

omit [Fact (n * (p * p) < base)] in
@[simp] theorem mat_one : (1 : Table n p).mat = 1 := read_id

instance : Semigroup (Table n p) where
  mul_assoc a b c := Table.injective (by simp only [mat_mul, mul_assoc])

instance : Monoid (Table n p) where
  one_mul a := Table.injective (by simp only [mat_mul,mat_one,one_mul])
  mul_one a := Table.injective (by simp only [mat_mul,mat_one,mul_one])
  npow := npowBinRec
  npow_zero := npowBinRec_zero
  npow_succ := npowBinRec_succ

instance (a b : Table n p) : Decidable (a = b) :=
  decidable_of_iff (a.rows = b.rows) ⟨fun h => Table.ext h,fun h => h ▸ rfl⟩

def matHom : Table n p →* Matrix (Fin n) (Fin n) (ZMod p) where
  toFun := Table.mat
  map_one' := mat_one
  map_mul' := mat_mul

def asUnit (a ai : Grid n) (ha : ∃ f, a = build n p f) (hi : ∃ f, ai = build n p f)
    (hl : prod p a ai = idGrid n p) (hr : prod p ai a = idGrid n p) : (Table n p)ˣ where
  val := ⟨a, ha⟩
  inv := ⟨ai, hi⟩
  val_inv := Table.ext hl
  inv_val := Table.ext hr

end AK3.Lift.PackedMatrix
