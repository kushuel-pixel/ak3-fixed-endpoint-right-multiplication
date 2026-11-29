import AK3LiftCubicSecondTrial

/-! Read a group word on a single packed matrix row. -/
namespace AK3.Lift.CubicRowReading

open Matrix DeepReturn PackedMatrix CubicSecondTrial

private instance : Fact (3 < base) := ⟨by decide⟩

section Rows
variable {n : ℕ} [Fact (n*(3*3) < base)]

def row (p : ℕ) (u : ℕ) : Fin n → ZMod p := fun i => (entry p u i.val : ℕ)
def nextRow (u : ℕ) (a : Table n 3) :=
  total n fun k => entry 3 u k * atNat a.rows k

theorem nextRow_sound (u : ℕ) (a : Table n 3) :
    row 3 (nextRow u a) = (row 3 u) ᵥ* a.mat := by
  funext j
  let v : Grid n := Vector.replicate n u
  have h := congrArg (fun b : Matrix (Fin n) (Fin n) (ZMod 3) => b j j) (read_prod v a.rows a.canonical)
  change read 3 (build n 3 (productEntry 3 v a.rows)) j j = _ at h
  rw [read_build] at h
  simpa only [row,nextRow,entry,productEntry,atNat_fin,Vector.getElem_ofFn,v,Vector.getElem_replicate,
    ZMod.natCast_mod,Matrix.mul_apply,Matrix.vecMul,
    dotProduct,PackedMatrix.read,Table.mat] using h

variable {rep : F →* (Table n 3)ˣ}

structure RowReading (rep : F →* (Table n 3)ˣ) (w : F) where
  run : ℕ → ℕ
  sound : ∀ u, row 3 (run u) = (row 3 u) ᵥ* (rep w).val.mat

def onRow {w : F} (a : MatrixReading rep w) : RowReading rep w :=
  ⟨(nextRow · a.value), fun u => by rw [a.sound]; exact nextRow_sound u a.value⟩

def RowReading.one : RowReading rep 1 := ⟨id,fun _ => by simp⟩

def RowReading.mul {w z : F} (a : RowReading rep w) (b : RowReading rep z) : RowReading rep (w*z) :=
  ⟨b.run ∘ a.run, fun u => by simp only [Function.comp_apply,b.sound,a.sound,vecMul_vecMul,
    map_mul,Units.val_mul,mat_mul]⟩

def RowReading.rename {u w : F} (a : RowReading rep u) (h : u = w) : RowReading rep w :=
  ⟨a.run, h ▸ a.sound⟩

def RowReading.pow {w : F} (a : RowReading rep w) : (j : ℕ) → RowReading rep (w^j)
  | 0 => RowReading.one.rename (pow_zero w).symm
  | j+1 => ((a.pow j).mul a).rename (pow_succ w j).symm

def signed {w : F} (a : RowReading rep w) (ai : RowReading rep w⁻¹) : (j : ℤ) → RowReading rep (w^j)
  | .ofNat j => (a.pow j).rename (by simp)
  | .negSucc j => (ai.pow (j+1)).rename (by simp)

end Rows

end AK3.Lift.CubicRowReading
