import AK3LiftCubicBoundaryAction
import Mathlib.Tactic.NoncommRing

namespace AK3.Lift.CubicBoundary

open Matrix
open CubicBoundaryAction (at63)
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord AK3.Lift.RowBlocks
open CubicTarget CubicConjugators CubicTrial PackedMatrix CubicSecondTrial

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private instance : Fact (3 < base) := ⟨by decide⟩

section Rows
variable {n : ℕ} [Fact (n*(3*3) < base)]

private def row (p : ℕ) (u : ℕ) : Fin n → ZMod p := fun i => (entry p u i.val : ℕ)
private def nextRow (u : ℕ) (a : Table n 3) :=
  total n fun k => entry 3 u k * atNat a.rows k

private theorem nextRow_sound (u : ℕ) (a : Table n 3) :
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

private structure RowReading (rep : F →* (Table n 3)ˣ) (w : F) where
  run : ℕ → ℕ
  sound : ∀ u, row 3 (run u) = (row 3 u) ᵥ* (rep w).val.mat

private def onRow {w : F} (a : MatrixReading rep w) : RowReading rep w :=
  ⟨(nextRow · a.value), fun u => by rw [a.sound]; exact nextRow_sound u a.value⟩

private def RowReading.one : RowReading rep 1 := ⟨id,fun _ => by simp⟩

private def RowReading.mul {w z : F} (a : RowReading rep w) (b : RowReading rep z) : RowReading rep (w*z) :=
  ⟨b.run ∘ a.run, fun u => by simp only [Function.comp_apply,b.sound,a.sound,vecMul_vecMul,
    map_mul,Units.val_mul,mat_mul]⟩

private def RowReading.rename {u w : F} (a : RowReading rep u) (h : u = w) : RowReading rep w :=
  ⟨a.run, h ▸ a.sound⟩

private def RowReading.pow {w : F} (a : RowReading rep w) : (j : ℕ) → RowReading rep (w^j)
  | 0 => RowReading.one.rename (pow_zero w).symm
  | j+1 => ((a.pow j).mul a).rename (pow_succ w j).symm

private def signed {w : F} (a : RowReading rep w) (ai : RowReading rep w⁻¹) : (j : ℤ) → RowReading rep (w^j)
  | .ofNat j => (a.pow j).rename (by simp)
  | .negSucc j => (ai.pow (j+1)).rename (by simp)

end Rows

private def indexed (k : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => []
  | n :: ns => (k,n) :: indexed (k+1) ns

private def nested : List ℤ → F
  | [] => 1
  | n :: ns => discrepancy^n * (Y*nested ns*Y⁻¹)

/-- Read successive shifts using just one conjugation by y per list position. -/
private theorem shifted_nested (k : ℤ) (ns : List ℤ) :
    shiftProduct (indexed k ns) = Y^k * nested ns * (Y^k)⁻¹ := by
  induction ns generalizing k with
  | nil => simp [shiftProduct,indexed,nested]
  | cons n ns ih =>
    simp only [indexed,shiftProduct,nested,translateD,conj_zpow,ih,zpow_add,zpow_one]
    group

/-- The signed coefficients of the 77 nonzero factors from the shared boundary
word, in ascending order from -59 to 59. Zeros retain the shift indexing. -/
def coefficients : List ℤ := [
  1,0,-1,-1,-1,0,-1,0,-1,1,0,-1,1,-1,-1,-1,-1,1,1,1,
  1,0,0,-1,0,0,1,1,0,1,1,1,1,-1,1,0,1,-1,0,-1,
  1,1,0,-1,1,-1,-1,0,1,-1,1,-1,-1,0,0,0,1,-1,1,2,
  0,3,4,0,0,0,1,-1,1,0,-1,-1,0,-1,-1,-1,0,-1,0,1,
  -1,0,1,1,-1,0,1,0,0,0,-1,1,0,-1,1,0,0,0,-1,1,
  0,1,-1,1,0,-1,0,0,1,-1,1,1,0,0,1,0,0,0,-1]

def boundaryFactors := indexed (-59) coefficients
def boundaryWord : F := shiftProduct boundaryFactors * trialWord

theorem boundary_signature : coefficients.length = 119 ∧
    (boundaryFactors.filter (fun p => p.2 != 0)).length = 77 ∧ shiftParity boundaryFactors = 7 := by
  decide +kernel

theorem boundary_at_180 : at180 (boundaryWord*r*boundaryWord⁻¹) = at180 e :=
  (shift_test_iff boundaryFactors).mpr (Or.inl boundary_signature.2.2)

private instance : Fact (63*(3*3) < base) := ⟨by decide⟩

private def nestedRead : (ns : List ℤ) → RowReading at63 (nested ns)
  | [] => RowReading.one
  | n :: ns =>
      let d := signed (onRow CubicBoundaryAction.rd) (onRow CubicBoundaryAction.rdi) n
      d.mul (((onRow CubicBoundaryAction.ry).mul (nestedRead ns)).mul (onRow CubicBoundaryAction.ryi))

private theorem boundary_form :
    (Y⁻¹)^59 * nested coefficients * Y^59 * trialWord = boundaryWord := by
  rw [boundaryWord,boundaryFactors,shifted_nested]
  have hy : Y^(-59 : ℤ) = (Y⁻¹)^59 := by rw [zpow_neg,inv_pow]; rfl
  rw [hy, inv_pow, inv_inv]

private def boundaryRead : RowReading at63 boundaryWord :=
  (((((onRow CubicBoundaryAction.ryi).pow 59).mul (nestedRead coefficients)).mul
    ((onRow CubicBoundaryAction.ry).pow 59)).mul (onRow CubicBoundaryAction.rz)).rename boundary_form

/-- The constant trit of the last column distinguishes z*r from e*z. -/
theorem boundary_fails_at_63 : at63 (boundaryWord*r*boundaryWord⁻¹) ≠ at63 e := by
  intro h
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul,← map_mul,← map_mul] at h
  let l := boundaryRead.mul (onRow CubicBoundaryAction.rr)
  let q := (onRow CubicBoundaryAction.re).mul boundaryRead
  have hl := l.sound 1
  have hq := q.sound 1
  rw [h,← hq] at hl
  have eq := congrFun hl (62 : Fin 63)
  have left : row 3 (l.run 1) (62 : Fin 63) = 1 := by decide +kernel
  have right : row 3 (q.run 1) (62 : Fin 63) = 0 := by decide +kernel
  rw [left,right] at eq
  exact one_ne_zero eq

theorem boundary_fails : CubicTarget.project (boundaryWord*r*boundaryWord⁻¹) ≠ CubicTarget.project e := by
  intro h
  apply boundary_fails_at_63
  simpa only [CubicBoundaryAction.fromQ_project] using congrArg CubicBoundaryAction.fromQ h

theorem boundary_fails_after_insertions {c : F} (same : rowProjection cube c = rowProjection cube v) :
    rowProjection (powerCandidate 6*c) (boundaryWord*r*boundaryWord⁻¹) ≠ rowProjection (powerCandidate 6*c) e :=
  fun h => boundary_fails (witness_in_quotient same h)

/-- The projection onto the homogeneous coordinate on the right. -/
private def lastColumn : Table 63 3 := Table.from 63 3 fun i j => if i = 62 ∧ j = 62 then 1 else 0

private abbrev Mat := Matrix (Fin 63) (Fin 63) (ZMod 3)
private def matrices : F →* Matˣ := (Units.map matHom).comp at63

private theorem generators_span (H : Subgroup F) (hx : X ∈ H) (hy : Y ∈ H) (w : F) : w ∈ H := by
  induction w using FreeGroup.induction_on with
  | one => exact H.one_mem
  | of i =>
    fin_cases i
    · exact hx
    · exact hy
  | inv_of _ ih => exact H.inv_mem ih
  | mul _ _ hu hv => exact H.mul_mem hu hv

private theorem matrix_val (g : F) : (matrices g).val = (at63 g).val.mat := rfl

private theorem affine_row (g : F) : lastColumn.mat * (matrices g).val = lastColumn.mat := by
  let H := CubicConjugators.rowStabilizer at63 lastColumn
  have hx : X ∈ H := by
    change lastColumn * (at63 X).val = lastColumn
    decide +kernel
  have hy : Y ∈ H := by
    change lastColumn * (at63 Y).val = lastColumn
    rw [CubicBoundaryAction.ry.sound]
    decide +kernel
  have keep : lastColumn * (at63 g).val = lastColumn := generators_span H hx hy g
  rw [matrix_val]
  exact (mat_mul _ _).symm.trans (congrArg Table.mat keep)

private theorem discrepancy_column :
    ((matrices discrepancy).val-1)*lastColumn.mat = (matrices discrepancy).val-1 := by
  change ((at63 discrepancy).val.mat-1)*lastColumn.mat = (at63 discrepancy).val.mat-1
  rw [CubicBoundaryAction.rd.sound,sub_mul,one_mul,sub_eq_sub_iff_add_eq_add,
    ←mat_mul,←mat_one (n := 63) (p := 3),←CubicConjugators.mat_plus,←CubicConjugators.mat_plus]
  exact congrArg Table.mat (by decide +kernel)

private theorem translations_commute {R : Type*} [Ring R] (p : R) (d g h : Rˣ)
    (col : (d.val-1)*p = d.val-1) (pd : p*d.val=p) (pg : p*g.val=p) (ph : p*h.val=p) :
    Commute (g*d*g⁻¹) (h*d*h⁻¹) := by
  let t := d.val-1
  have tp : t*p=t := col
  have pt : p*t=0 := by simp only [t,mul_sub,pd,mul_one,sub_self]
  have expand (u : Rˣ) (pu : p*u.val=p) :
      (u*d*u⁻¹).val = 1 + u.val*t := by
    have ip : p*u⁻¹.val=p := by calc
      _ = (p*u.val)*u⁻¹.val := by rw [pu]
      _ = p := by rw [mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    have ti : t*u⁻¹.val=t := by calc
      _ = (t*p)*u⁻¹.val := by rw [tp]
      _ = t := by rw [mul_assoc,ip,tp]
    change u.val*d.val*u⁻¹.val = _
    calc
      _ = u.val*u⁻¹.val + u.val*(t*u⁻¹.val) := by dsimp [t]; noncomm_ring
      _ = _ := by rw [←Units.val_mul,mul_inv_cancel,Units.val_one,ti]
  have cross (a b : Rˣ) (pb : p*b.val=p) : (a.val*t)*(b.val*t)=0 := by calc
    _ = a.val*((t*p)*(b.val*t)) := by rw [tp,mul_assoc]
    _ = a.val*(t*((p*b.val)*t)) := by simp only [mul_assoc]
    _ = 0 := by rw [pb,pt,mul_zero,mul_zero]
  apply Units.ext
  change (g*d*g⁻¹).val*(h*d*h⁻¹).val = (h*d*h⁻¹).val*(g*d*g⁻¹).val
  rw [expand g pg,expand h ph]
  simp only [add_mul,mul_add,mul_one,one_mul,cross g h ph,cross h g pg,add_zero]
  abel

private theorem reflect_commute (g h : F) (hc : Commute (matrices g) (matrices h)) :
    Commute (at63 g) (at63 h) := by
  apply Units.ext
  apply Table.injective
  change ((at63 g).val*(at63 h).val).mat = ((at63 h).val*(at63 g).val).mat
  rw [mat_mul,mat_mul]
  have eq := congrArg (fun v : Matˣ => v.val) hc.eq
  simpa only [Units.val_mul,matrix_val] using eq

/-- Even conjugates of D by arbitrary free words commute in this particular image. -/
theorem conjugated_discrepancies_commute (g h : F) :
    Commute (at63 (g*discrepancy*g⁻¹)) (at63 (h*discrepancy*h⁻¹)) := by
  apply reflect_commute (g*discrepancy*g⁻¹) (h*discrepancy*h⁻¹)
  simp only [map_mul,map_inv]
  exact translations_commute lastColumn.mat (matrices discrepancy) (matrices g) (matrices h)
    discrepancy_column (affine_row discrepancy) (affine_row g) (affine_row h)

private theorem discrepancy_cube (k : ℤ) : (at63 (translateD k))^3=1 := by
  have cube_eq : (at63 discrepancy)^3=1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val,CubicBoundaryAction.rd.sound]
    decide +kernel)
  simp only [translateD,map_mul,map_inv,conj_pow,cube_eq,mul_one,mul_inv_cancel]

/-- Discard zero translations in characteristic three and reduce all other counts. -/
def reduceCounts : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => []
  | (k,n) :: xs => if n%3=0 then reduceCounts xs else (k,n%3) :: reduceCounts xs
private def factor (p : ℤ × ℤ) := (at63 (translateD p.1))^p.2

private theorem reduced_product (xs : List (ℤ × ℤ)) :
    at63 (shiftProduct xs) = ((reduceCounts xs).map factor).prod := by
  induction xs with
  | nil => simp [shiftProduct,reduceCounts]
  | cons p xs ih =>
    rcases p with ⟨k,n⟩
    simp only [shiftProduct,map_mul,map_zpow,reduceCounts,ih]
    rw [zpow_eq_zpow_emod' n (discrepancy_cube k)]
    by_cases hz : n%3=0 <;> simp [hz,factor]

/-- Reordering the factors and independently changing signed counts by multiples
of three preserves the entire reading, for lists of any length. -/
theorem same_reading_of_perm {xs ys : List (ℤ × ℤ)} (perm : (reduceCounts xs).Perm (reduceCounts ys)) :
    at63 (shiftProduct xs) = at63 (shiftProduct ys) := by
  rw [reduced_product,reduced_product]
  apply (perm.map factor).prod_eq'
  apply List.pairwise_map.mpr
  apply List.pairwise_of_forall
  intro p q
  change Commute (factor p) (factor q)
  unfold factor
  apply Commute.zpow_right
  apply Commute.zpow_left
  unfold translateD
  exact conjugated_discrepancies_commute _ _

theorem reordered_fails_after_insertions {c : F} (same : rowProjection cube c = rowProjection cube v)
    {xs : List (ℤ × ℤ)} (perm : (reduceCounts xs).Perm (reduceCounts boundaryFactors)) :
    rowProjection (powerCandidate 6*c) ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) ≠
    rowProjection (powerCandidate 6*c) e := by
  intro hit
  have h := congrArg CubicBoundaryAction.fromQ (witness_in_quotient same hit)
  simp only [CubicBoundaryAction.fromQ_project,map_mul,map_inv,same_reading_of_perm perm] at h
  apply boundary_fails_at_63
  simpa only [boundaryWord,map_mul,map_inv] using h

/-- Read the signed counts in increasing index order. The same file is checked
against the unique solution modulo three on [-540,539] by GAP. -/
private def frontierDigits := (include_str "cubic_shift_radius540.txt").toList.filter (!·.isWhitespace)

private def signedCounts := frontierDigits.map fun c =>
  if c = '-' then (-1 : ℤ) else (c.toNat : ℤ) - ('0'.toNat : ℤ)

/-- Store the decoded counts and index pairs as literals for kernel reduction. -/
def frontierCounts : List ℤ := (eval% signedCounts.toArray).toList
def frontierFactors : List (ℤ × ℤ) :=
  (eval% (indexed (-540) frontierCounts).toArray).toList
def frontierWord : F := shiftProduct frontierFactors * trialWord

theorem frontier_signature : frontierCounts.length = 1080 ∧
    (frontierFactors.filter (fun p => p.2 != 0)).length = 721 ∧ shiftParity frontierFactors = 7 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

private theorem at180_of_parity (xs : List (ℤ × ℤ)) (h : shiftParity xs = 7) :
    at180 ((shiftProduct xs*trialWord)*r*(shiftProduct xs*trialWord)⁻¹) = at180 e :=
  (shift_test_iff xs).mpr (Or.inl h)

theorem frontier_at_180 : at180 (frontierWord*r*frontierWord⁻¹) = at180 e := by
  unfold frontierWord
  exact at180_of_parity frontierFactors frontier_signature.2.2

open Lean in
run_cmd do
  for n in [``boundary_signature,``boundary_at_180,``boundary_fails_at_63,``boundary_fails,
      ``boundary_fails_after_insertions,``conjugated_discrepancies_commute,
      ``same_reading_of_perm,``reordered_fails_after_insertions,``frontier_signature,``frontier_at_180] do
    let axs ← collectAxioms n
    unless axs.all ([``propext,``Classical.choice,``Quot.sound].contains ·) do
      throwError m!"Unexpected axiom for {n}: {axs}"

end AK3.Lift.CubicBoundary
