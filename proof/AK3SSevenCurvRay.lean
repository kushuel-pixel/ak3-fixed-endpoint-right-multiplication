import AK3SSevenCurvEndpoints

namespace AK3.SSeven.Curvature
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def turnPos (c : Corner) (k : Nat) : Nat :=
  (c.2.1+(if c.2.2 then k else faceSize c-k%faceSize c))%faceSize c

def turnPower (c : Corner) (k : Nat) : ℤ :=
  let n : ℤ := (((relator c.1)[turnPos c k]?).map Prod.snd).getD 0
  if c.2.2 then n else -n

/-- The coefficient on the incoming ray is read in reversed face order,
but has the sign of that corner in the vertex walk. -/
def cancelsAt (a b : Corner) (k : Nat) : Bool :=
  decide ((turnPower a k-turnPower (reverseRay b) k)%5=0)

def lengths (a b : Corner) : List Nat :=
  if a=reverseRay b then [] else
    ((List.range' 1 (min (faceSize a) (faceSize b)-1)).filter
      (fun k=>(List.range' 1 (k-1)).all (cancelsAt a b)))

def weightAt (a b : Corner) (k : Nat) : Option ℤ := do
  let l ← endpoint a k
  let r ← endpoint (reverseRay b) k
  pure (l+r)

def allRayWeights (a b : Corner) : Option (List ℤ) :=
  (lengths a b).mapM (weightAt a b)

/-- Missing interval entries cannot be interpreted as zero-weight existing
rays. Not yet the coverage lemma for all actual diagram rays. -/
theorem ray_positions_sound (a b : Corner) (k : Nat) (w : ℤ)
    (H : weightAt a b k=some w) :
    ∃ l r, endpoint a k=some l ∧ endpoint (reverseRay b) k=some r ∧ w=l+r := by
  cases E : endpoint a k with
  | none => simp [weightAt,E] at H
  | some l =>
    cases R : endpoint (reverseRay b) k with
    | none => simp [weightAt,E,R] at H
    | some r =>
      simp [weightAt,E,R] at H
      exact ⟨l,r,rfl,rfl,H.symm⟩

open Lean in
run_cmd do
  unless (← Lean.collectAxioms ``ray_positions_sound).all
      (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError "Unexpected axioms in ray_positions_sound"
end AK3.SSeven.Curvature
