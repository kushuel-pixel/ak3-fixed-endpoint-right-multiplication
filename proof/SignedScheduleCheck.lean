import EndpointRowBounds
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

namespace AK3.SignedScheduleCheck
set_option autoImplicit false

structure Rows where
  y₁ : Int
  x₁ : Int
  y₂ : Int
  x₂ : Int
  deriving DecidableEq

def identity : Rows := ⟨1, 0, 0, 1⟩
def negativeIdentity : Rows := ⟨-1, 0, 0, -1⟩

def step (m : Rows) (op : Bool × Int) : Rows :=
  if op.1 then ⟨m.y₁ + op.2 * m.y₂, m.x₁ + op.2 * m.x₂, m.y₂, m.x₂⟩
  else ⟨m.y₁, m.x₁, m.y₂ + op.2 * m.y₁, m.x₂ + op.2 * m.x₁⟩

def signs : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (signs n).map (1 :: ·) ++ (signs n).map (-1 :: ·)

def schedule (s : String) : List Bool := s.toList.map (· == 'A')

def run (s : List Bool) (e : List Int) : Rows :=
  (s.zip e).foldl step identity

def counts (name : String) : Nat × Nat :=
  let s := schedule name
  let matrices := (signs s.length).map (run s)
  ((matrices.filter (· == identity)).length, (matrices.filter (· == negativeIdentity)).length)

theorem signed_counts :
    (["ABABAB","ABBABB","BAABBB","BABABA","BABBAB","BBAABB","BBABBA","BBBAAB"].map counts)
      = [(6,2),(8,2),(12,0),(6,2),(8,2),(12,0),(8,2),(12,0)] := by
  decide +kernel

def centerCheck (name : String) (n : Nat) : Bool :=
  let s := schedule name
  (signs s.length).all fun e =>
    let out := run s e
    let m := run (s.take n) (e.take n)
    let xUnit := m.x₂ == 1 || m.x₂ == -1
    if out == identity then xUnit && m.y₂ == 0
    else if out == negativeIdentity then xUnit && (m.y₂ == 2 || m.y₂ == -2)
    else true

theorem center_exponents : centerCheck "ABBABB" 3 = true ∧ centerCheck "BBABBA" 2 = true := by
  decide +kernel

def firstRowCenter (name : String) (n : Nat) (paired : Bool) : Bool :=
  let s := schedule name
  (signs s.length).all fun e =>
    let out := run s e
    let m := run (s.take n) (e.take n)
    let xUnit := m.x₁.natAbs == 1
    let same := e[2]? == e[3]?
    if out == identity then
      xUnit && (m.y₁.natAbs == 0 || m.y₁.natAbs == 2) && (!paired || !same)
    else if out == negativeIdentity then
      xUnit && m.y₁ == 0 && (!paired || same)
    else true

theorem first_row_center_exponents :
    firstRowCenter "ABABAB" 3 false = true ∧ firstRowCenter "BABABA" 2 false = true ∧
    firstRowCenter "BABBAB" 2 true = true := by
  decide +kernel

def pairedCheck (name : String) : Bool :=
  let s := schedule name
  (signs s.length).all fun e =>
    let out := run s e
    let a := ((s.zip e).filter (·.1)).map Prod.snd
    if out == identity || out == negativeIdentity then out == identity && a.sum == 0
    else true

theorem paired_exponents :
    pairedCheck "BAABBB" = true ∧ pairedCheck "BBAABB" = true ∧
    pairedCheck "BBBAAB" = true := by
  decide +kernel

open AK3.SSeven AK3.SSeven.Endpoint Verify.AtomicSemantics

def matrix (state : GroupState) : Rows :=
  ⟨-ey state.1, ex state.1, -ey state.2, ex state.2⟩

abbrev Gauge := Bool × Bool

def withSign (flip : Bool) (x : Int) : Int := if flip then -x else x

def gauged (g : Gauge) (m : Rows) : Rows :=
  ⟨withSign g.1 m.y₁, withSign g.1 m.x₁, withSign g.2 m.y₂, withSign g.2 m.x₂⟩

def after (m : Move) (g : Gauge) : Gauge :=
  match m with
  | .m0 => (!g.1, g.2)
  | .m1 => (g.1, !g.2)
  | _ => g

def effects (m : Move) (g : Gauge) : List (Bool × Int) :=
  let flip := g.1 != g.2
  match m with
  | .m2 => [(true, withSign flip 1)]
  | .m3 => [(true, withSign flip (-1))]
  | .m4 => [(false, withSign flip 1)]
  | .m5 => [(false, withSign flip (-1))]
  | _ => []

theorem oriented_step (m : Move) (s : GroupState) (g : Gauge) :
    gauged (after m g) (matrix (groupStep m s)) =
      (effects m g).foldl step (gauged g (matrix s)) := by
  rcases s with ⟨r,t⟩
  rcases g with ⟨u,v⟩
  cases u <;> cases v <;> cases m <;>
    simp [after, matrix, gauged, withSign, groupStep, effects, step, ex, ey,
      Class31Height.exponent_mul, Class31Height.exponent_inv, Verify.X, Verify.Y] <;> omega

def switchTrace : List Move → Gauge → Gauge
  | [], g => g
  | m :: ms, g => switchTrace ms (after m g)

def shearTrace : List Move → Gauge → List (Bool × Int)
  | [], _ => []
  | m :: ms, g => effects m g ++ shearTrace ms (after m g)

theorem oriented_run (moves : List Move) (state : GroupState) (g : Gauge) :
    gauged (switchTrace moves g) (matrix (groupRun moves state)) =
      (shearTrace moves g).foldl step (gauged g (matrix state)) := by
  induction moves generalizing state g with
  | nil => rfl
  | cons m ms ih =>
    simp only [switchTrace, shearTrace, groupRun, List.foldl_append]
    rw [← oriented_step]
    exact ih (groupStep m state) (after m g)

theorem start_rows : matrix fixedStart = identity := by
  simp [matrix, identity, ex_f, ey_f, ex_r, ey_r]

theorem end_rows : matrix fixedEnd = identity := by
  simp [matrix, identity, ex_a, ey_a, ex_b, ey_b]

theorem signed_return (moves : List Move) (h : groupRun moves fixedStart = fixedEnd) :
    (shearTrace moves (false,false)).foldl step identity =
      gauged (switchTrace moves (false,false)) identity := by
  simpa [h,start_rows,end_rows,gauged,withSign,identity] using
    (oriented_run moves fixedStart (false,false)).symm

def det (m : Rows) : Int := m.y₁*m.x₂ - m.x₁*m.y₂

theorem step_det (m : Rows) (op : Bool × Int) : det (step m op) = det m := by
  rcases op with ⟨row,e⟩
  cases row <;> simp [step,det] <;> ring

theorem fold_det (tape : List (Bool × Int)) (m : Rows) :
    det (tape.foldl step m) = det m := by
  induction tape generalizing m with
  | nil => rfl
  | cons op tape ih => simp only [List.foldl_cons, ih, step_det]

theorem fixed_inversion_parity (moves : List Move) (h : groupRun moves fixedStart = fixedEnd) :
    (switchTrace moves (false,false)).1 = (switchTrace moves (false,false)).2 := by
  have D := congrArg det (signed_return moves h)
  rw [fold_det] at D
  generalize switchTrace moves (false,false) = g at D ⊢
  rcases g with ⟨u,v⟩
  cases u <;> cases v <;> simp_all [det, identity, gauged, withSign]

/-- The contribution of the paired additions after absorbing inversions. -/
theorem opposite_conjugates_comm {G : Type} [Group G] (q u v : G) :
    let h := u⁻¹ * v
    (u*q*u⁻¹) * (v*q⁻¹*v⁻¹) = u * (q*h*q⁻¹*h⁻¹) * u⁻¹ := by
  dsimp
  group

end AK3.SignedScheduleCheck

#print axioms AK3.SignedScheduleCheck.signed_counts
#print axioms AK3.SignedScheduleCheck.center_exponents
#print axioms AK3.SignedScheduleCheck.first_row_center_exponents
#print axioms AK3.SignedScheduleCheck.paired_exponents
#print axioms AK3.SignedScheduleCheck.signed_return
#print axioms AK3.SignedScheduleCheck.fixed_inversion_parity
#print axioms AK3.SignedScheduleCheck.opposite_conjugates_comm
