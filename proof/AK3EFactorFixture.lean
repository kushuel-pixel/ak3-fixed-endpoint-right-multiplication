import AK3EFactorCollar

namespace AK3.EFactor
open Verify.AtomicSemantics (Letter Word)
open AK3.EUniqueBridge.Fixture (x X y Y)
open AK3.Terminal.SPSM.E3Graph (flip)
open AK3.ESymbolic.Axis (wordDegree)
open FreeGroup (invRev reduce)

def f : Word := AK3.Class31Route.S.1
def r5 : Word := AK3.Class31Route.S.2
def r4 : Word := AK3.Class31Route.E3.2
def B (j : Fin 4) : Word :=
  reduce (List.replicate (j.val+1) y ++ r5 ++ List.replicate (j.val+1) Y)
def A (j : Fin 4) : Word := reduce (f++B j)

def literal (s : String) : Word := s.toList.map (fun c =>
  if c='x' then x else if c='y' then y else if c='X' then X else Y)

theorem exact_fixture : f=literal "XyyyxYYYY" ∧ r5=literal "xxYYYYYXyyyyy" ∧ r4=literal "xxYYYYXyyyy" ∧
    (List.ofFn A)=(["XyyyxYYYxxYYYYYXyyyy","XyyyxYYxxYYYYYXyyy","XyyyxYxxYYYYYXyy","XyyyxxxYYYYYXy"].map literal) ∧
    (List.ofFn B)=(["yxxYYYYYXyyyy","yyxxYYYYYXyyy","yyyxxYYYYYXyy","yyyyxxYYYYYXy"].map literal) := by decide +kernel

theorem exact_degrees :
    (wordDegree 0 f,wordDegree 1 f)=(0,-1) ∧
    (wordDegree 0 r4,wordDegree 1 r4)=(1,0) ∧
    ∀ j, (wordDegree 0 (A j),wordDegree 1 (A j))=(1,-1) ∧
         (wordDegree 0 (B j),wordDegree 1 (B j))=(1,0) := by
  decide +kernel

def alphabet : List Letter := [x,y,X,Y]
def extend (w : Word) : List Word :=
  (alphabet.filter (fun a=>w.getLast?≠some (flip a))).map (fun a=>w++[a])
def levels (lead : List Letter) : Nat→List Word
  | 0 => [[]]
  | 1 => lead.map (fun a=>[a])
  | n+2 => (levels lead (n+1)).flatMap extend

def heads (n : Nat) : List Word := levels [x,y] n
def tails (n : Nat) : List Word := (levels [x,X] n).map invRev
def shortBridges : List Word :=
  ([1,2,3,4] : List Nat).flatMap fun n =>
    (heads n).filter (fun w=>w.getLast?=some x ∨ w.getLast?=some X)

theorem exact_sizes : (heads 4).length=54 ∧ (tails 4).length=54 ∧ shortBridges.length=40 := by
  decide +kernel

def joinCollars (u v : Word) : Word :=
  let a := u.getLast?.getD x
  let b := v.head?.getD x
  if a≠flip b then u++v
  else
    let mid := (alphabet.find? (fun c=>c≠a ∧ c≠b)).getD x
    u++[mid]++v

def exceptionHead (j : Fin 4) : Word :=
  (["yxxY","yyxx","yyyx","yyyy"] : List String)[j.val]?.map literal |>.getD []
def exceptionTail : Word := literal "YYYx"
def sixFactor : Word := literal "XYYYYx"

def orient (pos : Bool) (P : Word) : Word := if pos then P else invRev P
def sign (pos : Bool) : Int := if pos then 1 else -1

/-- Columns in ambient x,y degrees. The last flag records whether the
two positive petal degree columns are [(1,-1),(1,0)] (source) or
[(0,-1),(1,0)] (target). The formula is exactly the unimodular
coordinate change; it does not assert the Christoffel representation. -/
def columns (F : Word→Int) (k : Nat) (P Q z : Word) (pos domB source : Bool) : Int×Int :=
  let U := orient pos P
  let mixed := cyclic F k (U++z++Q++invRev z)
  let u := cyclic F k U
  let v := cyclic F k Q
  let a := if domB then mixed-v else u
  let b := if domB then v else mixed-u
  (b,-sign pos*a+(if source then b else 0))

def sourceCols (F : Word→Int) (k : Nat) (j : Fin 4) (z : Word) (pos domB : Bool) : Int×Int :=
  columns F k (A j) (B j) z pos domB true
def targetCols (F : Word→Int) (k : Nat) (pos domB : Bool) : Int×Int :=
  columns F k f r4 [] pos domB false

theorem target_b_dominant_x (F : Word→Int) (k : Nat) (s : Bool) :
    (targetCols F k s true).1=cyclic F k r4 := rfl

theorem exact_six_target : cyclic (coordinate sixFactor) 5 r4= -1 := by decide +kernel

theorem exact_six_b : ∀ j, cyclic (coordinate sixFactor) 5 (B j)=0 := by decide +kernel

theorem paper_six_nine_each :
    ∀ j, ((alphabet.flatMap (fun a=>alphabet.map (fun b=>(a,b)))).filter (fun (a,b) =>
      (exceptionHead j).getLast?≠some (flip a) ∧ exceptionTail.head?≠some (flip b))).length=9 := by
  decide +kernel

theorem paper_six_long : ∀ (j : Fin 4) (a b : Letter),
    (exceptionHead j).getLast?≠some (flip a) → exceptionTail.head?≠some (flip b) →
    (sourceCols (coordinate sixFactor) 5 j
      (joinCollars (exceptionHead j++[a]) (b::exceptionTail)) true false).1=0 := by
  decide +kernel

open Lean in
run_cmd do
 for d in [``exact_fixture,``exact_degrees,``exact_sizes,``exact_six_target,``exact_six_b,``paper_six_long] do
  unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
   throwError m!"Unexpected axioms in {d}"
end AK3.EFactor
