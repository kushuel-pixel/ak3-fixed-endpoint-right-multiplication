import AK3LiftRepairFrame

/-! Two continuations of the 27-move route align both colors at the same
coordinate, keep both finite endpoints, and leave a first-row color flip. -/
namespace AK3.Lift.AlignedReturn
open Verify.AtomicSemantics AK3.SSeven.Endpoint AK3.Lift.DeepReturn AK3.Lift.FirstExcursion
set_option maxRecDepth 20000

/-- The sign refers to the first-row write at move 28. -/
inductive Branch where | plus | minus

def enter : Branch → Move | .plus => .m2 | .minus => .m3
def close : Branch → Move | .plus => .m3 | .minus => .m2

def turns : Branch → List Move
  | .plus => [.m6,.m8,.m8,.m8,.m8,.m7,.m7,.m8,.m7,.m8,.m6,.m6,.m8,.m8,.m8,.m8]
  | .minus => [.m9,.m9,.m9,.m9,.m9,.m7,.m9,.m9,.m7,.m9,.m7,.m9,.m9,.m6,.m6]

def at28 (br : Branch) := RepairFrame.route ++ [enter br]
def aligned (br : Branch) := at28 br ++ turns br
def finish (br : Branch) := aligned br ++ [close br]
abbrev state (ms : List Move) := groupRun ms (f,r)
def center : Branch → ℚ | .plus => -263/24 | .minus => 491/64

theorem before_alignment (br : Branch) (b : Bool) :
    action (state (at28 br)).1 (center br,b) = (center br,b) ∧
    action (state (at28 br)).2 (-5/16,b) = (-5/16,b) := by
  cases br <;> cases b <;> decide +kernel

theorem common_center (br : Branch) (b : Bool) :
    action (state (aligned br)).1 (-5/16,b) = (-5/16,b) ∧
    action (state (aligned br)).2 (-5/16,b) = (-5/16,b) ∧
    action (state (finish br)).1 (-5/16,b) = (-5/16,b) := by
  cases br <;> cases b <;> decide +kernel

private def degrees (p : GroupState) := ((ex p.1,ey p.1),(ex p.2,ey p.2))

theorem finite_endpoints (br : Branch) :
    (finish br).length = (match br with | .plus => 45 | .minus => 44) ∧
    (state (finish br)).2 = (state RepairFrame.route).2 ∧
    project Polygon.periodTest (state (finish br)) = project Polygon.periodTest (f,e) ∧
    project EarlyTurn.other (state (finish br)) = project EarlyTurn.other (f,e) ∧
    degrees (state (finish br)) = degrees (f,e) := by
  cases br <;> decide +kernel

theorem coordinate_return (br : Branch) (p : Point) :
    (action (state (finish br)).1 p).1 = p.1 := by
  obtain ⟨a,c,h⟩ := RepairFrame.affine_coordinate (state (finish br)).1
  have h₀ : (action (state (finish br)).1 (0,false)).1 = 0 := by cases br <;> decide +kernel
  have h₁ : (action (state (finish br)).1 (1,false)).1 = 1 := by cases br <;> decide +kernel
  rw [h] at h₀ h₁
  change a*0+c=0 at h₀
  change a*1+c=1 at h₁
  rw [h,show a=1 by linarith,show c=0 by linarith]
  ring

theorem color_residue (br : Branch) (b : Bool) :
    action (state (finish br)).1 (2,b) = (2,!b) := by
  cases br <;> cases b <;> decide +kernel

/-- Every permutation over the identity of the line acts fiberwise on just
two colors, so its square is the identity. -/
private theorem fiber_square (w : Equiv.Perm Point) (over : ∀ p, (w p).1 = p.1) : w^2 = 1 := by
  ext ⟨t,b⟩ : 1
  have atColor (k : Bool) : w (t,k) = (t,(w (t,k)).2) := Prod.ext (over _) rfl
  generalize hF : (w (t,false)).2 = u at *
  generalize hT : (w (t,true)).2 = v at *
  have h₀ := atColor false
  have h₁ := atColor true
  rw [hF] at h₀
  rw [hT] at h₁
  change w (w (t,b)) = (t,b)
  cases u <;> cases v <;> cases b <;> simp_all
  all_goals have bad := w.injective (h₀.trans h₁.symm); simp at bad

theorem residual_order (br : Branch) : orderOf (action (state (finish br)).1) = 2 := by
  apply orderOf_eq_prime (fiber_square _ (coordinate_return br))
  intro h
  have test := color_residue br false
  rw [h] at test
  contradiction

theorem finish_needs_two_first (br : Branch) (ms : List Move)
    (hit : (groupRun ms (state (finish br))).1 ∈ fNormal) : 2 ≤ aCount ms := by
  apply RepairFrame.return_needs_two _ _ (by cases br <;> decide +kernel)
    (Or.inl (by cases br <;> decide +kernel)) ms hit
  intro h
  have bad := color_residue br false
  rw [h] at bad
  contradiction

open Lean in
run_cmd do
  for n in [``before_alignment,``common_center,``finite_endpoints,``coordinate_return,
      ``color_residue,``residual_order,``finish_needs_two_first] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.AlignedReturn
