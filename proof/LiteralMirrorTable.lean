import DipoleLabels
import DipoleCharges

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv Scaffold LiteralCorners Surgery CoeffErasure

def faceWord (i : Sheet) (negative : Bool) : Word :=
  if negative then FreeGroup.invRev (face (some i)) else face (some i)

theorem switch_face (i : Sheet) (s : Bool) :
    faceWord i (!s)=FreeGroup.invRev (faceWord i s) := by
  cases s <;> simp [faceWord,FreeGroup.invRev_invRev]

def letter (w : Word) (j : Nat) : Letter := (w[j % w.length]?).getD c

def isT (l : Letter) : Bool := decide (l.1=1)

def atBack (w : Word) (j k : Nat) : Letter :=
  letter w (j+w.length-(k % w.length))

def distanceAfter (w : Word) (j : Nat) : Nat :=
  ((List.range 6).find? (fun k => (k != 0) && isT (letter w (j+k)))).getD 0

def distanceBefore (w : Word) (j : Nat) : Nat :=
  ((List.range 6).find? (fun k => (k != 0) && isT (atBack w j k))).getD 0

def afterTape (w : Word) (j : Nat) : Word :=
  (List.range (distanceAfter w j-1)).map (fun k => letter w (j+1+k))

def beforeTape (w : Word) (j : Nat) : Word :=
  ((List.range (distanceBefore w j-1)).map (fun k => atBack w j (k+1))).reverse

def indexBack (w : Word) (j : Nat) : Nat := w.length-1-j

def checkAfter (w : Word) (j : Nat) : Bool :=
  let d := distanceAfter w j
  decide (2≤d ∧ d≤5) && isT (letter w (j+d)) &&
    (List.range (d-1)).all (fun k => !isT (letter w (j+1+k)))

def checkBefore (w : Word) (j : Nat) : Bool :=
  let d := distanceBefore w j
  decide (2≤d ∧ d≤5) && isT (atBack w j d) &&
    (List.range (d-1)).all (fun k => !isT (atBack w j (k+1)))

def checkMirror (i : Sheet) (s : Bool) (j : Nat) : Bool :=
  let w := faceWord i s
  let v := faceWord i (!s)
  let k := indexBack w j
  decide (k<v.length ∧ letter v k=reflected (letter w j)) &&
  (!isT (letter w j) ||
    (checkAfter w j && checkBefore w j &&
      decide (afterTape w j = FreeGroup.invRev (beforeTape v k)) &&
      decide (beforeTape w j = FreeGroup.invRev (afterTape v k))))

/-- Both corners at each stable side are checked on every literal
position, with cyclic indexing including the ends of each row.
The inputs are the expanded words of the seven relators, in both
directions. The reflected position is fixed by the full inverse word,
not chosen to make a corner check pass. -/
theorem all_literal_mirror (i : Sheet) (s : Bool) :
    ((List.range (faceWord i s).length).all (checkMirror i s)) = true := by
  fin_cases i <;> cases s <;> decide +kernel

theorem mirror_entry (i : Sheet) (s : Bool) (j : Nat) (bound : j<(faceWord i s).length)
    (stable : isT (letter (faceWord i s) j)=true) :
    let w := faceWord i s
    let v := faceWord i (!s)
    let k := indexBack w j
    letter v k=reflected (letter w j) ∧
    checkAfter w j=true ∧ checkBefore w j=true ∧
    wordResidue (afterTape w j) = -wordResidue (beforeTape v k) ∧
    wordResidue (beforeTape w j) = -wordResidue (afterTape v k) := by
  have h := List.all_eq_true.mp (all_literal_mirror i s) j (List.mem_range.mpr bound)
  simp only [checkMirror,stable,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨_,hr⟩,⟨⟨⟨a,b⟩,c⟩,d⟩⟩
  exact ⟨hr,a,b,(congrArg wordResidue c).trans (residue_reverse _),
    (congrArg wordResidue d).trans (residue_reverse _)⟩

#print axioms all_literal_mirror
#print axioms mirror_entry
end AK3.SSeven.FreeCap.LiteralMirror
