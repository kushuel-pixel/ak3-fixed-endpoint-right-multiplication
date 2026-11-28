import AK3SSevenFiveCore

namespace AK3.SSeven.Curvature

def TwoPathBound {V : Type} (G : TurnGraph V) (P : V→V→Fin 5→ℤ) : Prop :=
  ∀ a c b s t, (c,s)∈G.arcs a → (b,t)∈G.arcs c → s+t≤P a b (G.residue a+G.residue c)

def ThreeJoinBound {V : Type} (G : TurnGraph V) (P : V→V→Fin 5→ℤ) (D : ℤ) : Prop :=
  ∀ a b h w, (a,w)∈G.arcs b → h+G.residue b=0 → P a b h+w≤D

def FourJoinBound {V : Type} (P : V→V→Fin 5→ℤ) (D : ℤ) : Prop :=
  ∀ a b r s, r+s=0 → P a b r+P b a s≤2*D

/-- Only a two-edge envelope is necessary for degrees three and four.
There is no division, no simple-cycle requirement and no sentinel
assumption in these two combining theorems. -/
theorem join_three_sound {V : Type} (G : TurnGraph V) (P : V→V→Fin 5→ℤ) (D : ℤ)
    (H : TwoPathBound G P) (K : ThreeJoinBound G P D)
    (a b c : V) (w x y : ℤ) (A : (b,w)∈G.arcs a) (B : (c,x)∈G.arcs b)
    (C : (a,y)∈G.arcs c)
    (R : G.residue a+G.residue b+G.residue c=0) : w+x+y≤D := by
  have A0 := H a b c w x A B
  have A1 := K a c (G.residue a+G.residue b) y C R
  omega

theorem join_four_sound {V : Type} (G : TurnGraph V) (P : V→V→Fin 5→ℤ) (D : ℤ)
    (H : TwoPathBound G P) (K : FourJoinBound P D)
    (a b c d : V) (w x y z : ℤ)
    (A : (b,w)∈G.arcs a) (B : (c,x)∈G.arcs b)
    (C : (d,y)∈G.arcs c) (E : (a,z)∈G.arcs d)
    (R : (G.residue a+G.residue b)+(G.residue c+G.residue d)=0) : w+x+y+z≤2*D := by
  have A0 := H a b c w x A B
  have A1 := H c d a y z C E
  have A2 := K a c (G.residue a+G.residue b) (G.residue c+G.residue d) R
  omega

open Lean in
run_cmd do
  for n in [``join_three_sound,``join_four_sound] do
    unless (← Lean.collectAxioms n).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {n}"
end AK3.SSeven.Curvature
