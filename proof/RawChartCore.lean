import RawMarkSeparation
import RawSigns

namespace AK3.SSeven.FreeCap.RawChart
open LiteralMirror
open Curvature hiding tape

/-- A port is a literal occurrence of t or t⁻¹, not an index in the
syllable table. Its rank is measured in the given signed spelling. -/
def ports (w : Word) : List Nat :=
  (List.range w.length).filter fun j => isT (letter w j)

def rank (w : Word) (j : Nat) : Nat := (ports w).idxOf j

def offset (i : Sheet) : Nat :=
  if factorAt (i,0,true) = some 0 then 0 else (relator i).length-1

def markIndex (i : Sheet) (s : Bool) (k : Nat) : Nat :=
  let n := (relator i).length
  (if s then n-1-k+offset i+1 else k+offset i)%n

def readAt (i : Sheet) (s : Bool) (j : Nat) : Corner :=
  (i,markIndex i s (rank (faceWord i s) j),!s)

def next (i : Sheet) (s : Bool) (j : Nat) : Nat :=
  let w := faceWord i s
  (j+distanceAfter w j)%w.length

def prev (i : Sheet) (s : Bool) (j : Nat) : Nat :=
  let w := faceWord i s
  (j+w.length-(distanceBefore w j % w.length))%w.length

def signFactor (l : Letter) : Fin 2 := if l.2 then 0 else 1

def decodeAt (i : Sheet) (s : Bool) (k : Nat) : Option Nat :=
  let n := (relator i).length
  let ix := if s then (offset i+n-k)%n else (k+n-offset i)%n
  (ports (faceWord i s))[ix]?

def portCheck (i : Sheet) (s : Bool) (j : Nat) : Bool :=
  let w := faceWord i s
  let d := next i s j
  let a := readAt i s j
  let k := indexBack w j
  let v := faceWord i (!s)
  decide (a.2.1 < (relator i).length ∧
    decodeAt i s a.2.1=some j ∧
    factorAt a=some (signFactor (letter w j)) ∧
    (↑(turnPower a 0) : ZMod 5)=CoeffErasure.wordResidue (beforeTape w j) ∧
    d<w.length ∧ isT (letter w d)=true ∧
    readAt i s d=advanceCorner a 1 ∧
    prev i s d=j ∧
    k<v.length ∧ isT (letter v k)=true ∧
    a=reverseRay (readAt i (!s) (next i (!s) k)))

end AK3.SSeven.FreeCap.RawChart
