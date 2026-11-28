import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.RestartSlots

structure Band where
  fromLine : Nat
  fromPhase : Int
  toLine : Nat
  toPhase : Int

/-- The eight fixed bands, in original order. Lines A through F are 0 through 5. -/
def bands : List Band :=
  [⟨0,0,1,-4⟩,⟨1,0,2,0⟩,⟨2,0,3,0⟩,⟨1,1,3,3⟩,
   ⟨0,2,4,-4⟩,⟨4,0,1,1⟩,⟨1,2,5,8⟩,⟨5,0,2,-7⟩]

def band (n : Nat) : Band := bands[n]?.getD ⟨0,0,0,0⟩
def seedU : List Int := [0,1,1,-1,0,0,0,0]
def seedV : List Int := [-1,0,0,0,1,1,0,0]
def seedW : List Int := [0,-1,0,0,0,0,1,1]

def pushed (edge : List Nat) (chain : List Int) (k : Fin 8) : Int :=
  (List.range 8).foldl (fun v i => v + if edge[i]?.getD 0 = k.val then chain[i]?.getD 0 else 0) 0

def turn (i j h : Nat) (k : Fin 8) : Int :=
  (if k.val = i then 1 else 0) + (if k.val = j then 1 else 0) - (if k.val = h then 1 else 0)

/-- The exact finite eight-coordinate pairing used by the arithmetic checker. -/
def dot {K : Type} [Add K] [Mul K] (d v : Fin 8 → K) : K :=
  d 0 * v 0 + d 1 * v 1 + d 2 * v 2 + d 3 * v 3 + d 4 * v 4 + d 5 * v 5 + d 6 * v 6 + d 7 * v 7

def coeff (d : List Int) (i : Fin 8) : Int := d[i.val]?.getD 0

def rejects (edge : List Nat) (i j h : Nat) (d : List Int) : Bool :=
  decide (dot (coeff d) (pushed edge seedU) = 0 ∧
          dot (coeff d) (pushed edge seedV) = 0 ∧
          dot (coeff d) (pushed edge seedW) = 0 ∧
          dot (coeff d) (turn i j h) ≠ 0)

def port (m side : Nat) (lines offsets : List Int) (e : Nat) : Int × Int :=
  let b := band e
  let l := if side = 0 then b.fromLine else b.toLine
  let p := if side = 0 then b.fromPhase else b.toPhase
  (lines[l]?.getD 0, (p + offsets[l]?.getD 0) % (m : Int))

def sameSlotFold (m side : Nat) (edge : List Nat) (lines offsets : List Int) : Bool :=
  (List.range 8).all fun a => (List.range 8).all fun b =>
    decide ((edge[a]?.getD 0 = edge[b]?.getD 0) ↔
      port m side lines offsets a = port m side lines offsets b)

def turnSlots (lines off3 off4 : List Int) (i j h : Nat) (p q : Int) : Bool :=
  let ai := band i
  let aj := band j
  let ah := band h
  let lineAt (n : Nat) := lines[n]?.getD 0
  decide (lineAt ai.toLine = lineAt aj.fromLine ∧ lineAt aj.toLine = lineAt ah.toLine ∧
    lineAt ah.fromLine = lineAt ai.fromLine ∧
    ((port 4 1 lines off4 h).2 - (port 4 1 lines off4 j).2) % 4 = p ∧
    ((port 3 0 lines off3 i).2 - (port 3 0 lines off3 h).2) % 3 = q)

def identityEdges : List Nat := [0,1,2,3,4,5,6,7]
def identityLines : List Int := [0,1,2,3,4,5]
def zeroOffsets : List Int := [0,0,0,0,0,0]

theorem positive32_slots :
    sameSlotFold 3 0 identityEdges identityLines zeroOffsets = true ∧
    sameSlotFold 4 1 identityEdges identityLines zeroOffsets = true ∧
    turnSlots identityLines zeroOffsets zeroOffsets 1 2 3 3 2 = true ∧
    turnSlots identityLines zeroOffsets zeroOffsets 1 2 3 3 1 = false := by
  decide +kernel

theorem positive32_pushed :
    ∀ k : Fin 8, turn 1 2 3 k = pushed identityEdges seedU k := by decide +kernel

theorem identity_no31 :
    ∀ i j h : Fin 8, turnSlots identityLines zeroOffsets zeroOffsets i.val j.val h.val 3 1 = false := by
  decide +kernel

open Lean in
run_cmd do
  for n in [``positive32_slots,``positive32_pushed,``identity_no31] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSlots
