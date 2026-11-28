import AK3SSevenFast

namespace AK3.SSeven
open Verify.AtomicSemantics
open AK3.EFactor (literal)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem literal_concat (a b : String) : literal (a++b)=literal a++literal b := by
  unfold literal
  rw [String.toList_append,List.map_append]
def partb0 : Word := literal "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXX"
def partb1 : Word := literal "XyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXX"
def partb2 : Word := literal "yyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXY"
def partb3 : Word := literal "YYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYY"
def partb4 : Word := literal "YYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyx"
def partb5 : Word := literal "YYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxx"
def partb6 : Word := literal "YYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxx"
def partb7 : Word := literal "YXyyyyyXYYYxxYYYXXyyyxYYYYYxyXyyyxYX"
def partb8 : Word := literal "yyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYY"
def partb9 : Word := literal "YYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYY"
def partb10 : Word := literal "YYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYY"
def partb11 : Word := literal "YYY"
theorem line_b : "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYY"=("xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXX"++"XyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXX"++"yyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXY"++"YYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYY"++"YYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyx"++"YYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxx"++"YYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxx"++"YXyyyyyXYYYxxYYYXXyyyxYYYYYxyXyyyxYX"++"yyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYY"++"YYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYY"++"YYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYY"++"YYY") := by decide +kernel
theorem b_base_pieces : bWord = partb0++partb1++partb2++partb3++partb4++partb5++partb6++partb7++partb8++partb9++partb10++partb11 := by
  unfold bWord
  conv_lhs => rw [line_b]
  simp only [literal_concat,partb0,partb1,partb2,partb3,partb4,partb5,partb6,partb7,partb8,partb9,partb10,partb11]
theorem b_pieces : bWord = partb0++partb1++partb2++partb3++partb4++partb5++partb6++partb7++partb8++partb9++partb10++partb11 := b_base_pieces
def partA0 : Word := literal "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXX"
def partA1 : Word := literal "XyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXX"
def partA2 : Word := literal "yyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXY"
def partA3 : Word := literal "YYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYY"
def partA4 : Word := literal "YYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyx"
def partA5 : Word := literal "YYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxx"
def partA6 : Word := literal "YYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxx"
def partA7 : Word := literal "YXyyyyyXYYYxxYYYXXyyyxYYYYYxyXX"
theorem line_A : "xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyxYYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxxYYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXYYYxxYYYXXyyyxYYYYYxyXX"=("xyyyxYXyyyyyXYYYxxyyyXXyyyxYYYYYxyXX"++"XyyyxYYYYxYYYxYXyyyyyXYYYxxYYYXyyyXX"++"yyyxYYYYYxyXyyyXyyyyXYYYxxxYXyyyyyXY"++"YYxxYYYYYYxyyyXXyyyxYYYYYxyXXXyyyxYY"++"YYxYYYxYXyyyyyXYYYxxYYYXyyyyyyXXyyyx"++"YYYYYxyXXXyyyxYYYYxYYYxYXyyyyyXYYYxx"++"YYYxyyyXXyyyxYYYYYxyXyyyXyyyyXYYYxxx"++"YXyyyyyXYYYxxYYYXXyyyxYYYYYxyXX") := by decide +kernel
theorem A_base_pieces : aWord = partA0++partA1++partA2++partA3++partA4++partA5++partA6++partA7 := by
  unfold aWord
  conv_lhs => rw [line_A]
  simp only [literal_concat,partA0,partA1,partA2,partA3,partA4,partA5,partA6,partA7]
def partAStart : Word := literal "X"
def partAEnd : Word := literal "x"
theorem A_pieces : AWord = partAStart ++ partA0++partA1++partA2++partA3++partA4++partA5++partA6++partA7 ++ partAEnd := by
  rw [AWord,A_base_pieces]
  rfl
open Lean in
run_cmd do
  for n in [``b_pieces,``A_pieces] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven
