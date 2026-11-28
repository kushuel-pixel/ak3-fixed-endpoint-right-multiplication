import AK3RestartSlotRgs
import AK3RestartSlotModel

namespace AK3.RestartSlots

def tag (p : List Nat) (e : Nat) : Nat := p[e]?.getD 0

def representativeBands (p : List Nat) : List Nat :=
  (List.range 8).filter fun a => !(List.range a).any (fun b => tag p a == tag p b)

def foldedBands (p : List Nat) : List (Nat × Nat) :=
  (List.range 8).filterMap fun a =>
    ((List.range a).find? (fun b => tag p a == tag p b)).map (fun b => (b,a))

def bandLine (side e : Nat) : Nat :=
  if side = 0 then (band e).fromLine else (band e).toLine

def bandPhase (side e : Nat) : Int :=
  if side = 0 then (band e).fromPhase else (band e).toPhase

def sameBlockContacts (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  ps.flatMap fun (a,b) => [(bandLine 0 a,bandLine 0 b),(bandLine 1 a,bandLine 1 b)]

def lineSeed : Array Nat := #[0,1,2,3,4,5]
def lineId (s : Array Nat) (i : Nat) : Nat := s[i]?.getD i

def lineMerge (s : Array Nat) (a b : Nat) : Array Nat :=
  let x := lineId s a
  let y := lineId s b
  if x = y then s else s.map fun i => if i = x then y else i

def lineGroups (eqs : List (Nat × Nat)) : Array Nat :=
  eqs.foldl (fun u (a,b) => lineMerge u a b) lineSeed

structure OffsetEq where
  a : Nat
  b : Nat
  delta : Int

def offsetSeed : Array (Nat × Int) := #[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)]
def potential (s : Array (Nat × Int)) (i : Nat) : Nat × Int := s[i]?.getD (i,0)

/-- Each entry represents shift(i)=shift(leader)+offset(i), modulo m. -/
def offsetMerge (m : Nat) (st : Array (Nat × Int)) (e : OffsetEq) :
    Option (Array (Nat × Int)) :=
  let (ra,da) := potential st e.a
  let (rb,db) := potential st e.b
  let extra := (e.delta - da + db) % (m : Int)
  if ra = rb then
    if extra = 0 then some st else none
  else some (st.map fun (r,d) => if r = ra then (rb,(d + extra) % (m : Int)) else (r,d))

def solveOffsets (m : Nat) (eqs : List OffsetEq) : Option (Array (Nat × Int)) :=
  eqs.foldl (fun st e => st.bind (fun a => offsetMerge m a e)) (some offsetSeed)

def residueLink (side a b : Nat) (difference : Int) : OffsetEq :=
  ⟨bandLine side a,bandLine side b,difference - bandPhase side a + bandPhase side b⟩

def foldedEquations (side : Nat) (ps : List (Nat × Nat)) : List OffsetEq :=
  ps.map fun (a,b) => residueLink side a b 0

def capacityOK (m side : Nat) (rs : List Nat) (ls : Array Nat) : Bool :=
  (List.range 6).all fun a =>
    decide ((rs.filter (fun b => lineId ls (bandLine side b) == a)).length ≤ m)

def hasNoForcedCollision (m side : Nat) (rs : List Nat) (ls : Array Nat)
    (os : Array (Nat × Int)) : Bool :=
  rs.all fun a => rs.all fun b =>
    if a ≥ b then true else
    let x := bandLine side a
    let y := bandLine side b
    if lineId ls x ≠ lineId ls y then true else
    let (ra,da) := potential os x
    let (rb,db) := potential os y
    if ra ≠ rb then true else
    decide ((bandPhase side a + da - bandPhase side b - db) % (m : Int) ≠ 0)

def slotPass (m side : Nat) (rs : List Nat) (lines : Array Nat) (es : List OffsetEq) : Bool :=
  if !capacityOK m side rs lines then false else
  match solveOffsets m es with
  | none => false
  | some os => hasNoForcedCollision m side rs lines os

def baseSlotPass (edge : List Nat) : Bool :=
  let rs := representativeBands edge
  let ps := foldedBands edge
  let ls := lineGroups (sameBlockContacts ps)
  slotPass 3 0 rs ls (foldedEquations 0 ps) && slotPass 4 1 rs ls (foldedEquations 1 ps)

def turnContacts (i j h : Nat) : List (Nat × Nat) :=
  [(bandLine 1 i,bandLine 0 j),(bandLine 1 j,bandLine 1 h),(bandLine 0 h,bandLine 0 i)]

/-- i,j,h are representative band ordinals, not the quotient labels. -/
def turnSlotPass (rs : List Nat) (ps : List (Nat × Nat)) (i j h : Nat)
    (peak valley : Int) : Bool :=
  let ls := lineGroups (sameBlockContacts ps ++ turnContacts i j h)
  slotPass 3 0 rs ls (foldedEquations 0 ps ++ [residueLink 0 i h valley]) &&
    slotPass 4 1 rs ls (foldedEquations 1 ps ++ [residueLink 1 h j peak])

abbrev SlotKey := List Nat × Nat × Nat × Nat

def turnKeys31 (edge : List Nat) : List SlotKey :=
  let rs := representativeBands edge
  let ps := foldedBands edge
  rs.flatMap fun i => rs.flatMap fun j => rs.filterMap fun h =>
    if h = i ∨ h = j then none else
    if turnSlotPass rs ps i j h 3 1 then some (edge,tag edge i,tag edge j,tag edge h) else none

theorem concrete_control :
    baseSlotPass identityEdges = true ∧
    turnSlotPass (representativeBands identityEdges) (foldedBands identityEdges) 1 2 3 3 2 = true ∧
    turnSlotPass (representativeBands identityEdges) (foldedBands identityEdges) 1 2 3 3 1 = false := by
  decide +kernel

theorem pilot_window :
    ((allPartitions.drop 128).take 64).filter baseSlotPass =
      [[0,0,0,1,2,2,2,2],[0,0,0,1,2,3,2,3]] := by decide +kernel

open Lean in
run_cmd do
  for n in [``concrete_control,``pilot_window] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.RestartSlots
