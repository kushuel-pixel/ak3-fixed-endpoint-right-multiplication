import AK3SSevenWords

namespace AK3.SSeven.Endpoint
open Verify.AtomicSemantics FreeGroup
open AK3.EFactor (literal)
set_option maxRecDepth 8000
open AK3.Class31Height (exponent exponent_mul exponent_inv)
open AK3.ESymbolic.Axis (degree_mk wordDegree)

def yExp : Verify.F →* Multiplicative Int :=
  FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (if i = 1 then 1 else 0))
abbrev ex := exponent 0
abbrev ey := exponent 1
theorem ex_mul (g h : Verify.F) : ex (g*h)=ex g + ex h := exponent_mul _ _ _
theorem ex_inv (g : Verify.F) : ex g⁻¹ = -ex g := exponent_inv _ _
theorem ey_mul (g h : Verify.F) : ey (g*h)=ey g + ey h := exponent_mul _ _ _
theorem ey_inv (g : Verify.F) : ey g⁻¹ = -ey g := exponent_inv _ _


theorem literal_append (s t : String) : literal (s ++ t) = literal s ++ literal t := by
  simp [AK3.EFactor.literal, String.toList_append]

theorem degrees_append (i : Fin 2) (s t : Word) :
    wordDegree i (s ++ t) = wordDegree i s + wordDegree i t := by
  rw [← degree_mk, ← mul_mk, exponent_mul, degree_mk, degree_mk]

theorem ex_f : ex (mk fWord) = (0) := by
  change exponent 0 (mk fWord) = _
  rw [degree_mk]
  decide +kernel
theorem ey_f : ey (mk fWord) = (-1) := by
  change exponent 1 (mk fWord) = _
  rw [degree_mk]
  decide +kernel
private theorem str_a : ("xyyyxYXyyyyyXYYYxxyyyXXy" ++ "yyxYYYYYxyXXXyyyxYYYYxYY" ++ "YxYXyyyyyXYYYxxYYYXyyyXX" ++ "yyyxYYYYYxyXyyyXyyyyXYYY" ++ "xxxYXyyyyyXYYYxxYYYYYYxy" ++ "yyXXyyyxYYYYYxyXXXyyyxYY" ++ "YYxYYYxYXyyyyyXYYYxxYYYX" ++ "yyyyyyXXyyyxYYYYYxyXXXyy" ++ "yxYYYYxYYYxYXyyyyyXYYYxx" ++ "YYYxyyyXXyyyxYYYYYxyXyyy" ++ "XyyyyXYYYxxxYXyyyyyXYYYx" ++ "xYYYXXyyyxYYYYYxyXX") = "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXX" := by decide +kernel
theorem ex_a : ex (mk aWord) = (0) := by
  change exponent 0 (mk aWord) = _
  rw [degree_mk]
  change wordDegree 0 (literal "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXX") = _
  rw [← str_a]
  have C0 : wordDegree 0 (literal "xyyyxYXyyyyyXYYYxxyyyXXy") = (0) := by decide +kernel
  have C1 : wordDegree 0 (literal "yyxYYYYYxyXXXyyyxYYYYxYY") = (1) := by decide +kernel
  have C2 : wordDegree 0 (literal "YxYXyyyyyXYYYxxYYYXyyyXX") = (-2) := by decide +kernel
  have C3 : wordDegree 0 (literal "yyyxYYYYYxyXyyyXyyyyXYYY") = (-1) := by decide +kernel
  have C4 : wordDegree 0 (literal "xxxYXyyyyyXYYYxxYYYYYYxy") = (4) := by decide +kernel
  have C5 : wordDegree 0 (literal "yyXXyyyxYYYYYxyXXXyyyxYY") = (-2) := by decide +kernel
  have C6 : wordDegree 0 (literal "YYxYYYxYXyyyyyXYYYxxYYYX") = (1) := by decide +kernel
  have C7 : wordDegree 0 (literal "yyyyyyXXyyyxYYYYYxyXXXyy") = (-3) := by decide +kernel
  have C8 : wordDegree 0 (literal "yxYYYYxYYYxYXyyyyyXYYYxx") = (3) := by decide +kernel
  have C9 : wordDegree 0 (literal "YYYxyyyXXyyyxYYYYYxyXyyy") = (0) := by decide +kernel
  have C10 : wordDegree 0 (literal "XyyyyXYYYxxxYXyyyyyXYYYx") = (0) := by decide +kernel
  have C11 : wordDegree 0 (literal "xYYYXXyyyxYYYYYxyXX") = (-1) := by decide +kernel
  simp only [literal_append, degrees_append, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11]
  decide
theorem ey_a : ey (mk aWord) = (-1) := by
  change exponent 1 (mk aWord) = _
  rw [degree_mk]
  change wordDegree 1 (literal "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXX") = _
  rw [← str_a]
  have C0 : wordDegree 1 (literal "xyyyxYXyyyyyXYYYxxyyyXXy") = (8) := by decide +kernel
  have C1 : wordDegree 1 (literal "yyxYYYYYxyXXXyyyxYYYYxYY") = (-5) := by decide +kernel
  have C2 : wordDegree 1 (literal "YxYXyyyyyXYYYxxYYYXyyyXX") = (0) := by decide +kernel
  have C3 : wordDegree 1 (literal "yyyxYYYYYxyXyyyXyyyyXYYY") = (3) := by decide +kernel
  have C4 : wordDegree 1 (literal "xxxYXyyyyyXYYYxxYYYYYYxy") = (-4) := by decide +kernel
  have C5 : wordDegree 1 (literal "yyXXyyyxYYYYYxyXXXyyyxYY") = (2) := by decide +kernel
  have C6 : wordDegree 1 (literal "YYxYYYxYXyyyyyXYYYxxYYYX") = (-7) := by decide +kernel
  have C7 : wordDegree 1 (literal "yyyyyyXXyyyxYYYYYxyXXXyy") = (7) := by decide +kernel
  have C8 : wordDegree 1 (literal "yxYYYYxYYYxYXyyyyyXYYYxx") = (-5) := by decide +kernel
  have C9 : wordDegree 1 (literal "YYYxyyyXXyyyxYYYYYxyXyyy") = (2) := by decide +kernel
  have C10 : wordDegree 1 (literal "XyyyyXYYYxxxYXyyyyyXYYYx") = (2) := by decide +kernel
  have C11 : wordDegree 1 (literal "xYYYXXyyyxYYYYYxyXX") = (-4) := by decide +kernel
  simp only [literal_append, degrees_append, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11]
  decide
theorem ex_r : ex (mk rWord) = (1) := by
  change exponent 0 (mk rWord) = _
  rw [degree_mk]
  decide +kernel
theorem ey_r : ey (mk rWord) = (0) := by
  change exponent 1 (mk rWord) = _
  rw [degree_mk]
  decide +kernel
private theorem str_b : ("xyyyxYXyyyyyXYYYxxyyyXXy" ++ "yyxYYYYYxyXXXyyyxYYYYxYY" ++ "YxYXyyyyyXYYYxxYYYXyyyXX" ++ "yyyxYYYYYxyXyyyXyyyyXYYY" ++ "xxxYXyyyyyXYYYxxYYYYYYxy" ++ "yyXXyyyxYYYYYxyXXXyyyxYY" ++ "YYxYYYxYXyyyyyXYYYxxYYYX" ++ "yyyyyyXXyyyxYYYYYxyXXXyy" ++ "yxYYYYxYYYxYXyyyyyXYYYxx" ++ "YYYxyyyXXyyyxYYYYYxyXyyy" ++ "XyyyyXYYYxxxYXyyyyyXYYYx" ++ "xYYYXXyyyxYYYYYxyXyyyxYX" ++ "yyyyyXYYYxxyyyXXyyyxYYYY" ++ "YxyXXXyyyxYYYYxYYYxYXyyy" ++ "yyXYYYxxYYYXyyyXXyyyxYYY" ++ "YYxyXyyyXyyyyXYYYxxxYXyy" ++ "yyyXYYYxxYYYYYY") = "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYY" := by decide +kernel
theorem ex_b : ex (mk bWord) = (1) := by
  change exponent 0 (mk bWord) = _
  rw [degree_mk]
  change wordDegree 0 (literal "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYY") = _
  rw [← str_b]
  have C0 : wordDegree 0 (literal "xyyyxYXyyyyyXYYYxxyyyXXy") = (0) := by decide +kernel
  have C1 : wordDegree 0 (literal "yyxYYYYYxyXXXyyyxYYYYxYY") = (1) := by decide +kernel
  have C2 : wordDegree 0 (literal "YxYXyyyyyXYYYxxYYYXyyyXX") = (-2) := by decide +kernel
  have C3 : wordDegree 0 (literal "yyyxYYYYYxyXyyyXyyyyXYYY") = (-1) := by decide +kernel
  have C4 : wordDegree 0 (literal "xxxYXyyyyyXYYYxxYYYYYYxy") = (4) := by decide +kernel
  have C5 : wordDegree 0 (literal "yyXXyyyxYYYYYxyXXXyyyxYY") = (-2) := by decide +kernel
  have C6 : wordDegree 0 (literal "YYxYYYxYXyyyyyXYYYxxYYYX") = (1) := by decide +kernel
  have C7 : wordDegree 0 (literal "yyyyyyXXyyyxYYYYYxyXXXyy") = (-3) := by decide +kernel
  have C8 : wordDegree 0 (literal "yxYYYYxYYYxYXyyyyyXYYYxx") = (3) := by decide +kernel
  have C9 : wordDegree 0 (literal "YYYxyyyXXyyyxYYYYYxyXyyy") = (0) := by decide +kernel
  have C10 : wordDegree 0 (literal "XyyyyXYYYxxxYXyyyyyXYYYx") = (0) := by decide +kernel
  have C11 : wordDegree 0 (literal "xYYYXXyyyxYYYYYxyXyyyxYX") = (0) := by decide +kernel
  have C12 : wordDegree 0 (literal "yyyyyXYYYxxyyyXXyyyxYYYY") = (0) := by decide +kernel
  have C13 : wordDegree 0 (literal "YxyXXXyyyxYYYYxYYYxYXyyy") = (0) := by decide +kernel
  have C14 : wordDegree 0 (literal "yyXYYYxxYYYXyyyXXyyyxYYY") = (-1) := by decide +kernel
  have C15 : wordDegree 0 (literal "YYxyXyyyXyyyyXYYYxxxYXyy") = (0) := by decide +kernel
  have C16 : wordDegree 0 (literal "yyyXYYYxxYYYYYY") = (1) := by decide +kernel
  simp only [literal_append, degrees_append, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15, C16]
  decide
theorem ey_b : ey (mk bWord) = (0) := by
  change exponent 1 (mk bWord) = _
  rw [degree_mk]
  change wordDegree 1 (literal "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYY") = _
  rw [← str_b]
  have C0 : wordDegree 1 (literal "xyyyxYXyyyyyXYYYxxyyyXXy") = (8) := by decide +kernel
  have C1 : wordDegree 1 (literal "yyxYYYYYxyXXXyyyxYYYYxYY") = (-5) := by decide +kernel
  have C2 : wordDegree 1 (literal "YxYXyyyyyXYYYxxYYYXyyyXX") = (0) := by decide +kernel
  have C3 : wordDegree 1 (literal "yyyxYYYYYxyXyyyXyyyyXYYY") = (3) := by decide +kernel
  have C4 : wordDegree 1 (literal "xxxYXyyyyyXYYYxxYYYYYYxy") = (-4) := by decide +kernel
  have C5 : wordDegree 1 (literal "yyXXyyyxYYYYYxyXXXyyyxYY") = (2) := by decide +kernel
  have C6 : wordDegree 1 (literal "YYxYYYxYXyyyyyXYYYxxYYYX") = (-7) := by decide +kernel
  have C7 : wordDegree 1 (literal "yyyyyyXXyyyxYYYYYxyXXXyy") = (7) := by decide +kernel
  have C8 : wordDegree 1 (literal "yxYYYYxYYYxYXyyyyyXYYYxx") = (-5) := by decide +kernel
  have C9 : wordDegree 1 (literal "YYYxyyyXXyyyxYYYYYxyXyyy") = (2) := by decide +kernel
  have C10 : wordDegree 1 (literal "XyyyyXYYYxxxYXyyyyyXYYYx") = (2) := by decide +kernel
  have C11 : wordDegree 1 (literal "xYYYXXyyyxYYYYYxyXyyyxYX") = (-2) := by decide +kernel
  have C12 : wordDegree 1 (literal "yyyyyXYYYxxyyyXXyyyxYYYY") = (4) := by decide +kernel
  have C13 : wordDegree 1 (literal "YxyXXXyyyxYYYYxYYYxYXyyy") = (-2) := by decide +kernel
  have C14 : wordDegree 1 (literal "yyXYYYxxYYYXyyyXXyyyxYYY") = (-1) := by decide +kernel
  have C15 : wordDegree 1 (literal "YYxyXyyyXyyyyXYYYxxxYXyy") = (4) := by decide +kernel
  have C16 : wordDegree 1 (literal "yyyXYYYxxYYYYYY") = (-6) := by decide +kernel
  simp only [literal_append, degrees_append, C0, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, C12, C13, C14, C15, C16]
  decide
end AK3.SSeven.Endpoint
