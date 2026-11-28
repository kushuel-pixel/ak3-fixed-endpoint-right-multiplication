import AK3RestartSlotChecker
import Mathlib.Data.Int.ModEq

namespace AK3.RestartSlots

def unitVec (target : Nat) (i : Fin 8) : Int := if i.val = target then 1 else 0

def coordinateTotal (v : Fin 8 → Int) : Int := dot (fun _ => 1) v

def seedTotalsOK (edge : List Nat) : Bool :=
  decide (coordinateTotal (pushed edge seedU) = 1 ∧
          coordinateTotal (pushed edge seedV) = 1 ∧
          coordinateTotal (pushed edge seedW) = 1)

def unitTable (edge : List Nat) : List (Fin 8 × Int × Int × Int) :=
  List.ofFn fun i => (i,pushed edge seedU i,pushed edge seedV i,pushed edge seedW i)

def modUnitMatch (m : Nat) (table : List (Fin 8 × Int × Int × Int))
    (target a b : Nat) : Bool :=
  table.all fun (i,u,v,w) =>
    decide (Int.ModEq (m : Int)
      ((a : Int) * u + (b : Int) * v + (1 - (a : Int) - (b : Int)) * w) (unitVec target i))

def foldHasNoUnitMod6 (edge : List Nat) : Bool :=
  let table := unitTable edge
  (representativeBands edge).all fun r => (List.range 6).all fun a => (List.range 6).all fun b =>
    !(modUnitMatch 6 table (tag edge r) a b)

def unitFoldCertificate (edge : List Nat) : Bool :=
  seedTotalsOK edge && foldHasNoUnitMod6 edge

theorem unitVec_total (k : Fin 8) : coordinateTotal (unitVec k.val) = 1 := by
  have h : ∀ k : Fin 8, coordinateTotal (unitVec k.val) = 1 := by decide +kernel
  exact h k

theorem unitFixtureThin :
    [([0,0,0,1,2,2,2,2] : List Nat),[0,0,1,2,1,2,1,2]].all unitFoldCertificate = true := by
  decide +kernel

theorem modulusControls :
    modUnitMatch 2 (unitTable [0,0,0,1,2,2,2,2]) 0 0 0 = true ∧
    modUnitMatch 3 (unitTable [0,0,1,2,1,2,1,2]) 1 2 0 = true ∧
    modUnitMatch 6 (unitTable [0,0,0,1,2,2,2,2]) 0 0 0 = false ∧
    modUnitMatch 6 (unitTable [0,0,1,2,1,2,1,2]) 1 2 0 = false := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``unitVec_total,``unitFixtureThin,``modulusControls] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
