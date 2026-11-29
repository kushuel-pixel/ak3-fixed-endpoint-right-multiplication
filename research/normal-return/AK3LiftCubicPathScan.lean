import AK3LiftCubicBoundary

/-! Check a centered product of shifts on a single row of a quotient action. -/
namespace AK3.Lift.CubicPathScan

open DeepReturn MiddleWord RowBlocks CubicConjugators CubicTrial
open CubicBoundary (indexed)
open CubicSecondTrial (MatrixReading)
open CubicRowReading PackedMatrix
open scoped Matrix

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
private instance : Fact (71*(3*3) < base) := ⟨by decide⟩
abbrev Rep := F →* (Table 71 3)ˣ

structure Readers (rep : Rep) where
  d : MatrixReading rep discrepancy
  di : MatrixReading rep discrepancy⁻¹
  y : MatrixReading rep Y
  yi : MatrixReading rep Y⁻¹
  z : MatrixReading rep trialWord
  r : MatrixReading rep DeepReturn.r
  e : MatrixReading rep DeepReturn.e

def walk : List ℤ → F
  | [] => 1
  | n :: ns => discrepancy^n * Y * walk ns

/-- Shifts at adjacent indices telescope, including indices with zero count. -/
theorem shifted_walk (k : ℤ) (ns : List ℤ) :
    shiftProduct (indexed k ns) = Y^k * walk ns * (Y^(k + ns.length : ℤ))⁻¹ := by
  induction ns generalizing k with
  | nil => simp [indexed,shiftProduct,walk]
  | cons n ns ih =>
    simp only [indexed,shiftProduct,walk,List.length_cons,Nat.cast_add,Nat.cast_one,
      translateD,conj_zpow,ih]
    have hk : k + 1 + (ns.length : ℤ) = k + ((ns.length : ℤ) + 1) := by omega
    rw [hk,zpow_add Y k 1,zpow_one]
    group

theorem walk_append (xs ys : List ℤ) : walk (xs++ys) = walk xs * walk ys := by
  induction xs with
  | nil => simp [walk]
  | cons n ns ih => simp [walk,ih,mul_assoc]

theorem flatten_walk (bs : List (List ℤ)) : (bs.map walk).prod = walk bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [walk_append,ih]


variable {rep : Rep}

private def walkRead (g : Readers rep) : (ns : List ℤ) → RowReading rep (walk ns)
  | [] => RowReading.one
  | n :: ns =>
    let d := signed (onRow g.d) (onRow g.di) n
    (d.mul (onRow g.y)).mul (walkRead g ns)

structure Segment (rep : Rep) where
  word : F
  read : RowReading rep word

private def back (g : Readers rep) (n : ℕ) : Segment rep := ⟨(Y⁻¹)^n,(onRow g.yi).pow n⟩
private def chunk (g : Readers rep) (ns : List ℤ) : Segment rep := ⟨walk ns,walkRead g ns⟩
private def trial (g : Readers rep) : Segment rep := ⟨trialWord,onRow g.z⟩
private def backs (g : Readers rep) (rad : ℕ) :=
  List.replicate (rad/30) (back g 30) ++ [back g (rad%30)]

def stages (g : Readers rep) (rad : ℕ) (bs : List (List ℤ)) :=
  backs g rad ++ bs.map (chunk g) ++ backs g rad ++ [trial g]

def spelled (ss : List (Segment rep)) := (ss.map Segment.word).prod
private theorem spelled_append (a b : List (Segment rep)) : spelled (a++b) = spelled a * spelled b := by
  simp [spelled]

private theorem spelled_backs (g : Readers rep) (rad : ℕ) : spelled (backs g rad) = (Y⁻¹)^rad := by
  simp only [backs,spelled,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,back,←pow_mul,←pow_add]
  congr 1
  omega

theorem stages_word (g : Readers rep) (rad : ℕ) (bs : List (List ℤ)) (xs : List ℤ)
    (hb : bs.flatten = xs) (hlen : xs.length = 2*rad) :
    spelled (stages g rad bs) = shiftProduct (indexed (-(rad : ℤ)) xs) * trialWord := by
  simp only [stages,spelled_append,spelled_backs,shifted_walk,hlen,Nat.cast_mul,Nat.cast_ofNat]
  simp only [spelled,List.map_map,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  change (Y⁻¹)^rad * (bs.map walk).prod * (Y⁻¹)^rad * trialWord = _
  rw [flatten_walk,hb]
  have h : -(rad : ℤ) + 2*rad = rad := by omega
  rw [h,zpow_neg]
  simp

def step (u : ℕ) (b : Segment rep) := b.read.run u

private theorem steps_sound (ss : List (Segment rep)) (u : ℕ) :
    row 3 (ss.foldl step u) = (row 3 u) ᵥ* (rep (spelled ss)).val.mat := by
  induction ss generalizing u with
  | nil => simp [spelled]
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,spelled,List.map_cons,List.prod_cons,map_mul,
      Units.val_mul,mat_mul,← Matrix.vecMul_vecMul]
    rw [step,b.read.sound]

/-- Verify each short segment against its supplied next row. -/
def checkRows (test : ℕ → Bool) (u : ℕ) : List (Segment rep) → List ℕ → Bool
  | [],[] => test u
  | b::bs,v::vs => step u b == v && checkRows test v bs vs
  | _,_ => false

private theorem checked (test : ℕ → Bool) (ss : List (Segment rep)) (u : ℕ) (vs : List ℕ)
    (h : checkRows test u ss vs = true) : test (ss.foldl step u) = true := by
  induction ss generalizing u vs with
  | nil =>
    cases vs with
    | nil => exact h
    | cons => simp [checkRows] at h
  | cons b bs ih =>
    cases vs with
    | nil => simp [checkRows] at h
    | cons v vs =>
      simp only [checkRows,Bool.and_eq_true,beq_iff_eq] at h
      simp only [List.foldl_cons,h.1]
      exact ih v vs h.2


def ltest (g : Readers rep) (digit v : ℕ) := entry 3 ((onRow g.r).run v) 70 == digit
def qtest (digit v : ℕ) := entry 3 v 70 == digit
def qstart (g : Readers rep) (u : ℕ) := (onRow g.e).run u

private theorem separate {w : F} (a : RowReading rep w) (br : RowReading rep r) (be : RowReading rep e)
    (u : ℕ) {i j : ℕ} (apart : (i : ZMod 3) ≠ (j : ZMod 3))
    (left : row 3 (br.run (a.run u)) (70 : Fin 71) = (i : ZMod 3))
    (right : row 3 (a.run (be.run u)) (70 : Fin 71) = (j : ZMod 3)) :
    rep (w*r*w⁻¹) ≠ rep e := by
  intro h
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul,← map_mul,← map_mul] at h
  have hl := (a.mul br).sound u
  have hq := (be.mul a).sound u
  rw [h,← hq] at hl
  have eq := congrFun hl (70 : Fin 71)
  change row 3 (br.run (a.run u)) (70 : Fin 71) = row 3 (a.run (be.run u)) (70 : Fin 71) at eq
  exact apart (left.symm.trans (eq.trans right))

private theorem leftValue (g : Readers rep) (i v : ℕ) (h : ltest g i v = true) :
    row 3 ((onRow g.r).run v) (70 : Fin 71) = (i : ZMod 3) := by
  unfold ltest at h
  exact congrArg (fun n : ℕ => (n : ZMod 3)) (beq_iff_eq.mp h)

private theorem rightValue (j v : ℕ) (h : qtest j v = true) :
    row 3 v (70 : Fin 71) = (j : ZMod 3) := by
  unfold qtest at h
  exact congrArg (fun n : ℕ => (n : ZMod 3)) (beq_iff_eq.mp h)

theorem fails (g : Readers rep) (ss : List (Segment rep)) (u i j : ℕ)
    (leftRows rightRows : List ℕ) (apart : (i : ZMod 3) ≠ (j : ZMod 3))
    (hl : checkRows (ltest g i) u ss leftRows = true)
    (hq : checkRows (qtest j) (qstart g u) ss rightRows = true) :
    rep (spelled ss*r*(spelled ss)⁻¹) ≠ rep e :=
  separate (show RowReading rep (spelled ss) from ⟨fun v => ss.foldl step v,steps_sound ss⟩)
    (onRow g.r) (onRow g.e) u apart
    (leftValue g i _ (checked _ ss u leftRows hl))
    (rightValue j _ (checked _ ss (qstart g u) rightRows hq))

end AK3.Lift.CubicPathScan
