import AK3SSevenCurvRay
import AK3SSevenHighData

namespace AK3.SSeven.Curvature

/-- An unexcluded full turn would agree throughout the shared shorter face. -/
def fullTurn (a b : Corner) : Bool :=
  (List.range' 1 (min (faceSize a) (faceSize b)-1)).all (cancelsAt a b)

def supportedCorner (a : Corner) : Prop := a.2.1 < faceSize a

def factorAt (a : Corner) := (((relator a.1)[a.2.1]?).map Prod.fst)

structure RayTape where
  corner : Corner
  size : Nat
  exp : Array Int
  ends : Array (Option Int)
  deriving Inhabited

def makeRayTape (c : Corner) : RayTape where
  corner := c
  size := faceSize c
  exp := (List.range (faceSize c)).toArray.map (turnPower c)
  ends := (List.range (faceSize c)).toArray.map (endpoint c)

def TapePairAt (t v : RayTape) (k : Nat) : Bool :=
  decide (((t.exp[k]?.getD 0)-(v.exp[k]?.getD 0))%5=0)

def tapeWeight (t v : RayTape) (k : Nat) : Option Int := do
  let l ← t.ends[k]?.getD none
  let r ← v.ends[k]?.getD none
  return l+r

def scanRay (t v : RayTape) : Nat → Nat → Option Int → Bool × Option Int
  | 0, _, w => (false,w)
  | n+1, k, w =>
    match tapeWeight t v k with
    | none => (false,none)
    | some z =>
      let w' := some (max (w.getD z) z)
      if TapePairAt t v k then scanRay t v n (k+1) w' else (true,w')

def tapeScan (a b : RayTape) : Bool × Option Int :=
  if a.corner=b.corner then (true,none)
  else scanRay a b (min a.size b.size-1) 1 none

theorem turnTape_eq (a b : Corner) (k : Nat)
    (h : k < min (faceSize a) (faceSize b)) :
    TapePairAt (makeRayTape a) (makeRayTape (reverseRay b)) k = cancelsAt a b k := by
  have ha : k < faceSize a := lt_of_lt_of_le h (min_le_left _ _)
  have hb : k < faceSize (reverseRay b) := lt_of_lt_of_le h (min_le_right _ _)
  simp [TapePairAt,makeRayTape,cancelsAt,ha,hb]

theorem weightTape_eq (a b : Corner) (k : Nat)
    (h : k < min (faceSize a) (faceSize b)) :
    tapeWeight (makeRayTape a) (makeRayTape (reverseRay b)) k = weightAt a b k := by
  have ha : k < faceSize a := lt_of_lt_of_le h (min_le_left _ _)
  have hb : k < faceSize (reverseRay b) := lt_of_lt_of_le h (min_le_right _ _)
  simp [tapeWeight,makeRayTape,weightAt,ha,hb]

end AK3.SSeven.Curvature
