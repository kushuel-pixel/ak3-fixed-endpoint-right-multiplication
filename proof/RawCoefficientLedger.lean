import RawChartCore

namespace AK3.SSeven.FreeCap.RawChart
open LiteralMirror
open scoped BigOperators

def coefficientRoute (w : Word) (j : Nat) :=
  (j+distanceAfter w j)%w.length

def coeffRouteCheck (w : Word) (j : Nat) : Bool :=
  isT (letter w j) || (
    let d := distanceAfter w j
    decide (0<d ∧ d≤5) && isT (letter w (j+d)) &&
      (List.range (d-1)).all (fun k=> !isT (letter w (j+k+1))))

def routedSum (w : Word) (u : Nat) : ZMod 5 :=
  ∑ j : Fin w.length, if isT (letter w j.val)=false ∧ coefficientRoute w j.val=u then
      CoeffErasure.residue (letter w j.val) else 0

def coeffSumCheck (w : Word) (u : Nat) : Bool :=
  decide (routedSum w u=CoeffErasure.wordResidue (beforeTape w u))

end AK3.SSeven.FreeCap.RawChart
