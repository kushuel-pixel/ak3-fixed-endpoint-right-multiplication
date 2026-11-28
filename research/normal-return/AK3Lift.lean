import AK3NormalReturn
import Verify.AtomicSemantics
import Mathlib.Tactic.Group

/-! Reuse the fourteen official move IDs in arbitrary images of the free group.
The left error is the actual row times the inverse of its reference row. -/
namespace AK3.Lift
open Verify.AtomicSemantics
variable {G : Type*} [Group G]

def imageStep (x y : G) (m : Move) (p : G × G) : G × G :=
  let (u,v) := p
  match m with
  | .m0 => (u⁻¹,v)
  | .m1 => (u,v⁻¹)
  | .m2 => (u*v,v)
  | .m3 => (u*v⁻¹,v)
  | .m4 => (u,v*u)
  | .m5 => (u,v*u⁻¹)
  | .m6 => (x*u*x⁻¹,v)
  | .m7 => (x⁻¹*u*x,v)
  | .m8 => (y*u*y⁻¹,v)
  | .m9 => (y⁻¹*u*y,v)
  | .m10 => (u,x*v*x⁻¹)
  | .m11 => (u,x⁻¹*v*x)
  | .m12 => (u,y*v*y⁻¹)
  | .m13 => (u,y⁻¹*v*y)

def imageRun (x y : G) (ms : List Move) (p : G × G) : G × G :=
  ms.foldl (fun s m => imageStep x y m s) p

def project (π : Verify.F →* G) (s : GroupState) := (π s.1, π s.2)

theorem project_step (π : Verify.F →* G) (m : Move) (s : GroupState) :
    project π (groupStep m s) = imageStep (π Verify.x) (π Verify.y) m (project π s) := by
  obtain ⟨u,v⟩ := s
  cases m <;> simp [imageStep, groupStep, project, Verify.X, Verify.Y]

theorem project_run (π : Verify.F →* G) (ms : List Move) (s : GroupState) :
    project π (groupRun ms s) = imageRun (π Verify.x) (π Verify.y) ms (project π s) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => rw [groupRun, ih, project_step]; rfl

theorem project_wordRun (π : Verify.F →* G) (ms : List Move) (w : WordState) :
    project π (evalState (wordRun ms w)) =
      imageRun (π Verify.x) (π Verify.y) ms (project π (evalState w)) := by
  rw [eval_wordRun, project_run]

/-- Compile a path from the normal-return lemma into the repository's move alphabet. -/
theorem reach_to_moves (x y : G) {p q : G × G}
    (h : NormalReturn.Reach ({x,y} : Set G) p q) :
    ∃ ms : List Move, imageRun x y ms p = q := by
  induction h with
  | refl => exact ⟨[],rfl⟩
  | @tail s t _ step ih =>
    obtain ⟨ms, hms⟩ := ih
    suffices hstep : ∃ m, imageStep x y m s = t by
      obtain ⟨m, hm⟩ := hstep
      exact ⟨ms ++ [m], by simpa [imageRun, List.foldl_append, imageRun] using
        (show imageStep x y m (imageRun x y ms p) = t by rw [hms, hm])⟩
    cases step with
    | first hu =>
      cases hu with
      | invert => exact ⟨.m0,rfl⟩
      | add => exact ⟨.m2,rfl⟩
      | sub => exact ⟨.m3,rfl⟩
      | conj g hg =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with (rfl|rfl)|(h|h)
        · exact ⟨.m6,rfl⟩
        · exact ⟨.m8,rfl⟩
        · subst x; exact ⟨.m7, by simp [imageStep]⟩
        · subst y; exact ⟨.m9, by simp [imageStep]⟩
    | second hu =>
      cases hu with
      | invert => exact ⟨.m1,rfl⟩
      | add => exact ⟨.m4,rfl⟩
      | sub => exact ⟨.m5,rfl⟩
      | conj g hg =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with (rfl|rfl)|(h|h)
        · exact ⟨.m10,rfl⟩
        · exact ⟨.m12,rfl⟩
        · subst x; exact ⟨.m11, by simp [imageStep]⟩
        · subst y; exact ⟨.m13, by simp [imageStep]⟩

def error (p q : G × G) := (p.1*q.1⁻¹, p.2*q.2⁻¹)

theorem error_one_iff (p q : G × G) : error p q = (1,1) ↔ p = q := by
  simp [error, Prod.ext_iff, mul_inv_eq_one]

theorem error_mem_ker_iff (π : Verify.F →* G) (p q : GroupState) :
    (error p q).1 ∈ π.ker ∧ (error p q).2 ∈ π.ker ↔ project π p = project π q := by
  simp [error, MonoidHom.mem_ker, project, Prod.ext_iff, mul_inv_eq_one]

/-- Exact transport, with both states following the same move. -/
def errorStep (x y : G) (m : Move) (ref d : G × G) : G × G :=
  let (a,b) := ref
  let (k,l) := d
  let conj := fun c w : G => c*w*c⁻¹
  match m with
  | .m0 => (conj a⁻¹ k⁻¹,l)
  | .m1 => (k,conj b⁻¹ l⁻¹)
  | .m2 => (k * conj a l,l)
  | .m3 => (k * conj (a*b⁻¹) l⁻¹,l)
  | .m4 => (k,l * conj b k)
  | .m5 => (k,l * conj (b*a⁻¹) k⁻¹)
  | .m6 => (conj x k,l)
  | .m7 => (conj x⁻¹ k,l)
  | .m8 => (conj y k,l)
  | .m9 => (conj y⁻¹ k,l)
  | .m10 => (k,conj x l)
  | .m11 => (k,conj x⁻¹ l)
  | .m12 => (k,conj y l)
  | .m13 => (k,conj y⁻¹ l)

theorem error_step (x y : G) (m : Move) (p q : G × G) :
    error (imageStep x y m p) (imageStep x y m q) = errorStep x y m q (error p q) := by
  obtain ⟨u,v⟩ := p
  obtain ⟨a,b⟩ := q
  cases m <;> apply Prod.ext <;> simp [imageStep, errorStep, error, mul_assoc]

/-- In the quotient this loop fixes (u,1). Upstairs it appends [v,y] to row one. -/
def twist : List Move := [.m2,.m12,.m3,.m13]

theorem twist_action (x y u v : G) :
    imageRun x y twist (u,v) = (u*(v*y*v⁻¹*y⁻¹),v) := by
  simp [imageRun, imageStep, twist, mul_assoc]

/-- Every prefix, including the conjugation of row two, fixes the projected state. -/
theorem twist_stationary (x y u : G) (m : Move) (hm : m ∈ twist) :
    imageStep x y m (u,1) = (u,1) := by
  simp only [twist, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> simp [imageStep]

end AK3.Lift

namespace AK3.Lift
open Verify.AtomicSemantics
variable {G : Type*} [Group G]

theorem unit_pair_fixed (x y : G) (ms : List Move) :
    imageRun x y ms (1,1) = (1,1) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change imageRun x y ms (imageStep x y m (1,1)) = _
    cases m <;> simpa [imageStep] using ih

/-- Algebraic triviality of the official AK(3) presentation. -/
theorem braid_power_trivial (x y : G)
    (braid : x*y*x = y*x*y) (powEq : x^3 = y^4) : x = 1 ∧ y = 1 := by
  have conjugate : (x*y)*x*(x*y)⁻¹ = y := by
    rw [braid]
    group
  have cubed : (x*y)*x^3*(x*y)⁻¹ = y^3 := by
    rw [← conj_pow, conjugate]
  have central : (x*y)*x^3*(x*y)⁻¹ = x^3 := by
    calc
      _ = x * (y*y^4*y⁻¹) * x⁻¹ := by rw [powEq]; group
      _ = x*y^4*x⁻¹ := by group
      _ = x^3 := by rw [← powEq]; group
  have hy : y = 1 := by
    have h : y^3 * y = y^3 * 1 := by rw [← pow_succ, ← powEq, ← central, cubed, mul_one]
    exact mul_left_cancel h
  have hx : x = 1 := by simpa [hy, mul_assoc] using conjugate
  exact ⟨hx,hy⟩

end AK3.Lift
