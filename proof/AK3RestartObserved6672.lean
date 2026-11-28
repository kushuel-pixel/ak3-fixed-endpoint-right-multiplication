import AK3RestartObserved39

namespace AK3.RestartObserved
open Verify.AtomicSemantics Verify.ReducedWords
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.Class31Entry (f)
open AK3.RestartBands AK3.RestartCoset AK3.RestartHistory
open AK3.RestartKnownBlock (row39 exact_prefix39 nielsen14to26 conjugate27to37 then38to39)
noncomputable section

def moves40to66 : List Verify.AtomicSemantics.Move := [.m1,.m1,.m4,.m1,.m13,.m13,.m13,.m5,.m0,.m3,.m0,.m1,.m4,.m1,.m1,.m0,.m1,.m4,.m1,.m2,.m13,.m1,.m1,.m5,.m1,.m10,.m13]
def moves67to72 : List Verify.AtomicSemantics.Move := [.m4,.m13,.m13,.m11,.m4,.m12]
theorem moves_later_ids : moves40to66.map moveId = [1, 1, 4, 1, 13, 13, 13, 5, 0, 3, 0, 1, 4, 1, 1, 0, 1, 4, 1, 2, 13, 1, 1, 5, 1, 10, 13] ∧
    moves67to72.map moveId = [4, 13, 13, 11, 4, 12] := ⟨rfl,rfl⟩

def row66 : WordState := (row39.1,[yLetter,yLetter,xLetter,YLetter,XLetter,YLetter,xLetter])
def h66 : Verify.F := FreeGroup.mk [xLetter,xLetter,yLetter,yLetter,yLetter,yLetter]
def q66 : Verify.F := FreeGroup.mk row66.2
def frame66 : Frame := shiftedFrame h66 f q66

theorem row66_actual : actual frame66 = evalState row66 := by
  rw [frame66,shiftedFrame_actual]
  exact Prod.ext (by rw [show (evalState row66).1 = f from by rw [AK3.Class31Shear.f_word]; decide +kernel]) rfl

private theorem quotient66 :
    fPi (h66*q66*h66⁻¹) = fx*fx*fy^(6:ℤ)*fx*fy^(-1:ℤ)*fx⁻¹*fy^(-1:ℤ)*fx*fy^(-4:ℤ)*fx⁻¹*fx⁻¹ := by
  have e : h66*q66*h66⁻¹ = Verify.x*Verify.x*Verify.y^(6:ℤ)*Verify.x*Verify.y^(-1:ℤ)*Verify.x⁻¹*Verify.y^(-1:ℤ)*Verify.x*Verify.y^(-4:ℤ)*Verify.x⁻¹*Verify.x⁻¹ := by decide +kernel
  rw [e]
  simp only [map_mul,map_zpow,map_inv,fx,fy]

theorem row66_loop :
    rightMove baseL (fPi (h66*q66*h66⁻¹)) (coset baseL 1) = coset baseL 1 := by
  rw [quotient66,← pt_base]
  have band := all_endpoints baseL le_rfl
  have edge0 : rightMove baseL fx (pt gA (3))=pt gB (0) := advance (band.1) (1)
  have edge1 : rightMove baseL fx (pt gB (0))=pt gC (0) := advance (band.2.1) (0)
  have edge3 : rightMove baseL fx (pt gC (6))=pt gD (8) := advance (band.2.2.1) (2)
  have edge5 : rightMove baseL fx⁻¹ (pt gD (7))=pt gB (4) := retreat (advance (band.2.2.2.1) (1))
  have edge7 : rightMove baseL fx (pt gB (3))=pt gC (4) := advance (band.2.1) (1)
  have edge9 : rightMove baseL fx⁻¹ (pt gC (0))=pt gB (0) := retreat (advance (band.2.1) (0))
  have edge10 : rightMove baseL fx⁻¹ (pt gB (0))=pt gA (3) := retreat (advance (band.1) (1))
  rw [rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul]
  rw [edge0,edge1,hop gC (0) (6) (6) (by decide),edge3,hop gD (8) (-1) (7) (by decide),edge5,hop gB (4) (-1) (3) (by decide),edge7,hop gC (4) (-4) (0) (by decide),edge9,edge10]

theorem row66_second_mem : fPi frame66.v ∈ baseL :=
  (rightPerm_base_iff baseL _).1 row66_loop

theorem row66_first_mem : fPi frame66.u ∈ baseL :=
  shiftedFrame_first_mem h66

theorem row66_columns : expPair frame66.u = (0,-1) ∧ expPair frame66.v = (1,0) := by
  have ef : expPair f = (0,-1) := by
    have e := row39_columns.1
    rw [show expPair frame39.u = expPair f from exp_conj _ _] at e
    exact e
  refine ⟨(exp_conj _ _).trans ef,(exp_conj _ _).trans ?_⟩
  apply Prod.ext <;> unfold expPair q66 AK3.Class31Height.exponent <;>
    rw [FreeGroup.lift_mk] <;> rfl

theorem row66_det : determinant (expPair frame66.u) (expPair frame66.v) = 1 := by
  rw [row66_columns.1,row66_columns.2]
  decide +kernel

def row72 : WordState := (row39.1,[XLetter,yLetter,yLetter,xLetter,yLetter,xLetter,YLetter,YLetter,YLetter,YLetter,YLetter])
def h72 : Verify.F := FreeGroup.mk [xLetter,xLetter]
def q72 : Verify.F := FreeGroup.mk row72.2
def frame72 : Frame := shiftedFrame h72 f q72

theorem row72_actual : actual frame72 = evalState row72 := by
  rw [frame72,shiftedFrame_actual]
  exact Prod.ext (by rw [show (evalState row72).1 = f from by rw [AK3.Class31Shear.f_word]; decide +kernel]) rfl

private theorem quotient72 :
    fPi (h72*q72*h72⁻¹) = fx*fx*fx⁻¹*fy^(2:ℤ)*fx*fy^(1:ℤ)*fx*fy^(-5:ℤ)*fx⁻¹*fx⁻¹ := by
  have e : h72*q72*h72⁻¹ = Verify.x*Verify.x*Verify.x⁻¹*Verify.y^(2:ℤ)*Verify.x*Verify.y^(1:ℤ)*Verify.x*Verify.y^(-5:ℤ)*Verify.x⁻¹*Verify.x⁻¹ := by decide +kernel
  rw [e]
  simp only [map_mul,map_zpow,map_inv,fx,fy]

theorem row72_loop :
    rightMove baseL (fPi (h72*q72*h72⁻¹)) (coset baseL 1) = coset baseL 1 := by
  rw [quotient72,← pt_base]
  have band := all_endpoints baseL le_rfl
  have edge0 : rightMove baseL fx (pt gA (3))=pt gB (0) := advance (band.1) (1)
  have edge1 : rightMove baseL fx (pt gB (0))=pt gC (0) := advance (band.2.1) (0)
  have edge2 : rightMove baseL fx⁻¹ (pt gC (0))=pt gB (0) := retreat (advance (band.2.1) (0))
  have edge4 : rightMove baseL fx (pt gB (2))=pt gF (8) := advance (band.2.2.2.2.2.2.1) (0)
  have edge6 : rightMove baseL fx (pt gF (9))=pt gC (5) := advance (band.2.2.2.2.2.2.2) (3)
  have edge8 : rightMove baseL fx⁻¹ (pt gC (0))=pt gB (0) := retreat (advance (band.2.1) (0))
  have edge9 : rightMove baseL fx⁻¹ (pt gB (0))=pt gA (3) := retreat (advance (band.1) (1))
  rw [rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul,rightMove_mul]
  rw [edge0,edge1,edge2,hop gB (0) (2) (2) (by decide),edge4,hop gF (8) (1) (9) (by decide),edge6,hop gC (5) (-5) (0) (by decide),edge8,edge9]

theorem row72_second_mem : fPi frame72.v ∈ baseL :=
  (rightPerm_base_iff baseL _).1 row72_loop

theorem row72_first_mem : fPi frame72.u ∈ baseL :=
  shiftedFrame_first_mem h72

theorem row72_columns : expPair frame72.u = (0,-1) ∧ expPair frame72.v = (1,-2) := by
  have ef : expPair f = (0,-1) := by
    have e := row39_columns.1
    rw [show expPair frame39.u = expPair f from exp_conj _ _] at e
    exact e
  refine ⟨(exp_conj _ _).trans ef,(exp_conj _ _).trans ?_⟩
  apply Prod.ext <;> unfold expPair q72 AK3.Class31Height.exponent <;>
    rw [FreeGroup.lift_mk] <;> rfl

theorem row72_det : determinant (expPair frame72.u) (expPair frame72.v) = 1 := by
  rw [row72_columns.1,row72_columns.2]
  decide +kernel

theorem rows_40to72 :
    wordRun moves40to66 row39 = row66 ∧ wordRun moves67to72 row66 = row72 := by
  refine ⟨?_,?_⟩ <;> decide +kernel

def prefix66 : List Verify.AtomicSemantics.Move :=
  (AK3.RestartStep13.prefix13 ++ nielsen14to26 ++ conjugate27to37 ++ then38to39) ++ moves40to66

def prefix72 : List Verify.AtomicSemantics.Move := prefix66 ++ moves67to72

theorem exact66_frame :
    groupRun prefix66 (evalState AK3.Class31Route.S) = actual frame66 := by
  rw [prefix66,AK3.Class31Route.groupRun_append,exact_prefix39,← eval_wordRun,
    rows_40to72.1,row66_actual]

theorem exact72_frame :
    groupRun prefix72 (evalState AK3.Class31Route.S) = actual frame72 := by
  rw [prefix72,AK3.Class31Route.groupRun_append,exact66_frame,row66_actual,
    ← eval_wordRun,rows_40to72.2,row72_actual]
end

open Lean in
run_cmd do
 for d in [``moves_later_ids,``row66_actual,``row66_loop,``row66_columns,``row66_first_mem,
     ``row66_second_mem,``row66_det,``row72_actual,``row72_loop,``row72_columns,
     ``row72_first_mem,``row72_second_mem,``row72_det,``rows_40to72,``exact66_frame,``exact72_frame] do
  let used ← Lean.collectAxioms d
  unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"Unexpected axioms: {used}"
end AK3.RestartObserved
