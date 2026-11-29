import AK3LiftEarlyTurn
import Mathlib.Data.Rat.Floor

/-! An infinite permutation action detects when an exact short-exit route
has to use its first word outside the normal closure of the starting one. -/
namespace AK3.Lift.FirstExcursion
open Verify.AtomicSemantics AK3.SSeven AK3.SSeven.Endpoint AK3.Lift.DeepReturn
set_option maxRecDepth 16000

abbrev Point := ℚ × Bool

private def color (t : ℚ) (b : Bool) := if ⌊t⌋ % 4 = 3 then !b else b

private theorem color_twice (t : ℚ) (b : Bool) : color t (color t b) = b := by
  by_cases h : ⌊t⌋ % 4 = 3 <;> simp [color,h]

private theorem color_period (t : ℚ) (b : Bool) : color (t+4) b = color t b := by
  have hf : ⌊t+4⌋ = ⌊t⌋ + 4 := Int.floor_add_intCast t 4
  simp [color,hf]

private def slide (d : ℚ) : Equiv.Perm Point where
  toFun p := (p.1+d,p.2)
  invFun p := (p.1-d,p.2)
  left_inv p := by simp
  right_inv p := by simp

private def scale : Equiv.Perm Point where
  toFun p := (3*p.1/4,color p.1 p.2)
  invFun p := (4*p.1/3,color (4*p.1/3) p.2)
  left_inv := by
    rintro ⟨t,b⟩
    change (4*(3*t/4)/3,color (4*(3*t/4)/3) (color t b)) = _
    rw [show 4*(3*t/4)/3 = t by ring, color_twice]
  right_inv := by
    rintro ⟨t,b⟩
    change (3*(4*t/3)/4,color (4*t/3) (color (4*t/3) b)) = _
    rw [show 3*(4*t/3)/4 = t by ring, color_twice]

def action : F →* Equiv.Perm Point := FreeGroup.lift fun i => if i = 0 then scale else slide 1

private theorem at_x : action X = scale := rfl
private theorem at_y : action Y = slide 1 := rfl

private theorem slide_pow (n : ℕ) : (slide 1)^n = slide n := by
  induction n with
  | zero => ext ⟨t,b⟩ : 1; change (t,b) = (t + (0 : ℕ),b); simp
  | succ n ih =>
    rw [pow_succ,ih]
    ext ⟨t,b⟩ : 1
    change (t+1+n,b) = (t+↑(n+1),b)
    push_cast
    ring_nf

theorem action_f : action f = 1 := by
  have h : (slide 1)^3 * scale = scale * (slide 1)^4 := by
    rw [slide_pow,slide_pow]
    ext ⟨t,b⟩ : 1
    change (3*t/4+3,color t b) = (3*(t+4)/4,color (t+4) b)
    rw [color_period]
    congr 1
    ring
  rw [f_form]
  simp only [map_mul,map_inv,map_pow,at_x,at_y]
  rw [mul_assoc scale⁻¹, h]
  group

def HasFixed (v : Equiv.Perm Point) := ∃ p, v p = p

theorem r_coordinate (p : Point) :
    (action r p).1 - 15/4 = (3/4)*(p.1 - 15/4) := by
  rw [r_form]
  simp only [map_mul,map_inv,map_pow,at_x,at_y,slide_pow]
  change 3*(3*(4*(p.1+5)/3-5)/4)/4 - 15/4 = _
  ring

theorem r_center (b : Bool) : action r (15/4,b) = (15/4,!b) := by
  cases b <;> decide +kernel

/-- Only t = 15/4 can return to its original coordinate, and there r swaps colors. -/
theorem r_no_fixed : ¬HasFixed (action r) := by
  rintro ⟨⟨t,b⟩,hp⟩
  rw [r_form] at hp
  simp only [map_mul,map_inv,map_pow,at_x,at_y,slide_pow] at hp
  have ht := congrArg Prod.fst hp
  change 3*(3*(4*(t+5)/3-5)/4)/4 = t at ht
  have value : t = 15/4 := by linarith
  subst t
  cases b <;> revert hp <;> decide +kernel

theorem e_has_fixed : HasFixed (action e) := by
  refine ⟨(3/4,false),?_⟩
  rw [e_form]
  simp only [map_mul,map_inv,map_pow,at_x,at_y]
  decide +kernel

theorem fixed_inv (v : Equiv.Perm Point) : HasFixed v⁻¹ ↔ HasFixed v := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p, (congrArg v h).symm.trans (v.apply_symm_apply p)⟩
  · rintro ⟨p,h⟩
    exact ⟨p, (congrArg v.symm h).symm.trans (v.symm_apply_apply p)⟩

theorem fixed_conj (g v : Equiv.Perm Point) : HasFixed (g*v*g⁻¹) ↔ HasFixed v := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨g.symm p,g.injective (h.trans (g.apply_symm_apply p).symm)⟩
  · rintro ⟨p,h⟩
    refine ⟨g p,?_⟩
    change g (v (g.symm (g p))) = g p
    rw [g.symm_apply_apply,h]

theorem fixed_rev_conj (g v : Equiv.Perm Point) : HasFixed (g⁻¹*v*g) ↔ HasFixed v := by
  simpa only [inv_inv] using fixed_conj g⁻¹ v

private def seen (s : GroupState) := HasFixed (action s.2)

/-- Locate the first change from false to true for a property of states. -/
theorem first_gain (P : GroupState → Prop) (ms : List Move) (s : GroupState)
    (before : ¬P s) (after : P (groupRun ms s)) :
    ∃ l m r, ms = l ++ m :: r ∧ (∀ i, ¬P (groupRun (l.take i) s)) ∧
      P (groupStep m (groupRun l s)) := by
  classical
  induction ms generalizing s with
  | nil => exact (before after).elim
  | cons m ms ih =>
    by_cases next : P (groupStep m s)
    · exact ⟨[],m,ms,rfl,fun i => by simpa [groupRun] using before,next⟩
    · obtain ⟨l,b,r,eq,earlier,found⟩ := ih _ next after
      refine ⟨m::l,b,r,congrArg (m :: ·) eq,?_,found⟩
      rintro (_|i)
      · exact before
      · exact earlier i

private theorem gain_step (m : Move) (s : GroupState) (before : ¬seen s)
    (after : seen (groupStep m s)) :
    (m = .m4 ∨ m = .m5) ∧ action s.1 ≠ 1 := by
  obtain ⟨a,b⟩ := s
  cases m <;> simp_all [seen,groupStep,Verify.X,Verify.Y,fixed_inv,fixed_conj,fixed_rev_conj]
  all_goals intro h; simp_all

/-- A sequence without a first-row multiplication preserves whether the first
word acts as the identity, even when the word itself is inverted or conjugated. -/
theorem first_unchanged (ms : List Move) (s : GroupState) (hz : aCount ms = 0) :
    action (groupRun ms s).1 = 1 ↔ action s.1 = 1 := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨a,b⟩ := s
    obtain ⟨hm,ht⟩ := Nat.add_eq_zero_iff.mp hz
    rw [groupRun,ih _ ht]
    cases m <;> simp_all [aInc,groupStep,Verify.X,Verify.Y,mul_eq_one_iff_eq_inv]

theorem normal_killed : fNormal ≤ action.ker :=
  Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr action_f)

/-- Every exact route uses the first word outside the normal closure of f at
the first second-row fixed point. First-row multiplications surround that move. -/
theorem short_exit_crossing (ms : List Move) (hit : groupRun ms (f,r) = (f,e)) :
    ∃ l m tail, ms = l ++ m :: tail ∧ (m = .m4 ∨ m = .m5) ∧
      0 < aCount l ∧ 0 < aCount tail ∧
      (groupRun l (f,r)).1 ∉ fNormal ∧
      (∀ i, ¬HasFixed (action (groupRun (l.take i) (f,r)).2)) ∧
      HasFixed (action (groupStep m (groupRun l (f,r))).2) := by
  have endSeen : seen (groupRun ms (f,r)) := hit ▸ e_has_fixed
  obtain ⟨l,m,tail,eq,earlier,found⟩ := first_gain seen ms (f,r) r_no_fixed endSeen
  have before : ¬seen (groupRun l (f,r)) := by simpa using earlier l.length
  obtain ⟨write,nontrivial⟩ := gain_step m _ before found
  have after : action (groupStep m (groupRun l (f,r))).1 ≠ 1 := by
    rcases write with h|h <;> subst m <;> exact nontrivial
  rw [eq,Class31Route.groupRun_append,groupRun] at hit
  refine ⟨l,m,tail,eq,write,?_,?_,fun hn => nontrivial (normal_killed hn),earlier,found⟩
  · by_contra! hz
    exact nontrivial ((first_unchanged l (f,r) (by omega)).mpr action_f)
  · by_contra! hz
    apply after
    apply (first_unchanged tail _ (by omega)).mp
    rw [hit]
    exact action_f

/-- The obstruction for the literal short exit allows arbitrary first words
in the normal closure of f throughout the route. -/
theorem frozen_short_exit_impossible (ms : List Move)
    (inside : ∀ i, (groupRun (ms.take i) (f,r)).1 ∈ fNormal) :
    wordRun ms Endpoints.start ≠ targetPair := by
  intro hit
  have exactHit : groupRun ms (f,r) = (f,e) :=
    (eval_wordRun ms Endpoints.start).symm.trans (congrArg evalState hit)
  obtain ⟨l,m,tail,eq,_,_,_,outside,_,_⟩ := short_exit_crossing ms exactHit
  apply outside
  simpa [eq] using inside l.length

/-- Moves 8 and 9 use the two rows in turn, starting at the earlier seven-move fork. -/
def nine := EarlyTurn.fork ++ [.m3,.m5]
def thirteen := nine ++ [.m13,.m10,.m13,.m10]
def fifteen := thirteen ++ [.m4,.m2]
private abbrev state (ms : List Move) := groupRun ms (f,r)
private abbrev frame := Y⁻¹ * X⁻¹ * Y^5
private abbrev s := frame * r * frame⁻¹
private abbrev g := X * Y⁻¹ * X * Y⁻¹

/-- With the first seven moves prescribed, no choice of move 8 can produce
a fixed point for the second word. -/
theorem eighth_no_fixed (m : Move) : ¬HasFixed (action (state (EarlyTurn.fork ++ [m])).2) := by
  have pair : state EarlyTurn.fork = (f,s) := by decide +kernel
  have before : ¬seen (f,s) := by
    simpa only [seen,s,map_mul,map_inv,fixed_conj] using r_no_fixed
  change ¬seen (groupRun (EarlyTurn.fork ++ [m]) (f,r))
  rw [Class31Route.groupRun_append]
  change ¬seen (groupStep m (state EarlyTurn.fork))
  rw [pair]
  intro found
  exact (gain_step m (f,s) before found).2 action_f

theorem ninth_crossing :
    ¬HasFixed (action (state (EarlyTurn.fork ++ [.m3])).2) ∧
    (state (EarlyTurn.fork ++ [.m3])).1 ∉ fNormal ∧
    (∀ b, action (state nine).2 (32/3,b) = (32/3,b)) ∧
    EarlyTurn.other (state nine).2 = EarlyTurn.other e := by
  refine ⟨eighth_no_fixed .m3,?_,?_,by decide +kernel⟩
  · intro hn
    have acts := normal_killed hn
    change action (state (EarlyTurn.fork ++ [.m3])).1 = 1 at acts
    have moves : action (state (EarlyTurn.fork ++ [.m3])).1 (0,false) ≠ (0,false) := by
      decide +kernel
    exact moves (congrArg (fun v : Equiv.Perm Point => v (0,false)) acts)
  · intro b
    cases b <;> decide +kernel

private def degrees (p : GroupState) := ((ex p.1,ey p.1),(ex p.2,ey p.2))

/-- Both five-point images of the second row match at step 13. The original
period stays exactly two throughout, including the two-step exponent repair. -/
theorem branch_tests :
    (∀ i : Fin 16, orderOf (Polygon.periodTest (state (fifteen.take i.val)).2) = 2) ∧
    Polygon.periodTest (state thirteen).2 = Polygon.periodTest e ∧
    EarlyTurn.other (state thirteen).2 = EarlyTurn.other e ∧
    (∀ b, action (state thirteen).2 (75/16,b) = (75/16,b)) ∧
    degrees (state thirteen) = ((-1,-1),(2,1)) ∧
    degrees (state fifteen) = degrees (f,e) ∧
    Polygon.periodTest (state fifteen).2 ≠ Polygon.periodTest e ∧
    orderOf (EarlyTurn.other (state fifteen).2) = 3 := by
  have allTwo : ∀ i : Fin 16,
      let v := Polygon.periodTest (state (fifteen.take i.val)).2
      v^2 = 1 ∧ v ≠ 1 := by decide +kernel
  refine ⟨fun i => orderOf_eq_prime (allTwo i).1 (allTwo i).2,by decide +kernel,
    by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel,
    orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩
  intro b
  cases b <;> decide +kernel

private theorem last_image : action (state fifteen).2 =
    action g * (action s)^2 * (action g)⁻¹ * (action s)⁻¹ := by
  have word : (state fifteen).2 = g * (s * (f*s⁻¹)⁻¹) * g⁻¹ * (f*s⁻¹) := by decide +kernel
  rw [word]
  simp only [map_mul,map_inv,action_f,one_mul,inv_inv,pow_two]

theorem fifteen_no_fixed : ¬HasFixed (action (state fifteen).2) := by
  rintro ⟨⟨t,b⟩,hp⟩
  have ht := congrArg Prod.fst hp
  rw [last_image] at ht
  simp only [g,s,frame,r_form,map_mul,map_inv,map_pow,at_x,at_y,slide_pow,
    mul_inv_rev,inv_inv,pow_two,Equiv.Perm.mul_apply] at ht
  dsimp [scale,slide] at ht
  have value : t = 13/64 := by linarith
  subst t
  cases b <;> revert hp <;> decide +kernel

/-- Keep the same row multiplications as in the failed repair, but shift
the second word three times before the first multiplication. -/
def eighteen := thirteen ++ [.m12,.m12,.m12,.m4,.m2]

private def fixedAt : Fin 10 → ℚ :=
  ![32/3,29/3,29/4,25/4,75/16,91/16,107/16,123/16,349/64,349/64]

theorem shifted_repair :
    (∀ i : Fin 19, orderOf (Polygon.periodTest (state (eighteen.take i.val)).2) = 2) ∧
    (∀ j : Fin 10, HasFixed (action (state (eighteen.take (9+j.val))).2)) ∧
    degrees (state eighteen) = degrees (f,e) ∧
    project Polygon.periodTest (state eighteen) = project Polygon.periodTest (f,e) ∧
    orderOf (EarlyTurn.other (state eighteen).2) = 2 ∧ orderOf (EarlyTurn.other e) = 5 := by
  have allTwo : ∀ i : Fin 19,
      let v := Polygon.periodTest (state (eighteen.take i.val)).2
      v^2 = 1 ∧ v ≠ 1 := by decide +kernel
  have fixed : ∀ j : Fin 10,
      action (state (eighteen.take (9+j.val))).2 (fixedAt j,false) = (fixedAt j,false) := by
    decide +kernel
  exact ⟨fun i => orderOf_eq_prime (allTwo i).1 (allTwo i).2,
    fun j => ⟨(fixedAt j,false),fixed j⟩,by decide +kernel,by decide +kernel,
    orderOf_eq_prime (by decide +kernel) (by decide +kernel),EarlyTurn.other_start_orders.2⟩

/-- Three conjugations preserve the other five-point period. Its drop is
at move 17, when the changed first row is multiplied back into the second. -/
theorem other_period_drop :
    (∀ i : Fin 4, orderOf (EarlyTurn.other (state (eighteen.take (13+i.val))).2) = 5) ∧
    EarlyTurn.other (state (eighteen.take 14)).2 ≠ EarlyTurn.other e ∧
    orderOf (EarlyTurn.other (state (eighteen.take 17)).2) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have allFive : ∀ i : Fin 4,
      let v := EarlyTurn.other (state (eighteen.take (13+i.val))).2
      v^5 = 1 ∧ v ≠ 1 := by decide +kernel
  exact ⟨fun i => orderOf_eq_prime (allFive i).1 (allFive i).2,by decide +kernel,
    orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩

open Lean in
run_cmd do
  for name in [``action_f, ``r_no_fixed, ``e_has_fixed, ``short_exit_crossing,
      ``frozen_short_exit_impossible, ``eighth_no_fixed, ``ninth_crossing, ``branch_tests, ``fifteen_no_fixed, ``shifted_repair, ``other_period_drop] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"

end AK3.Lift.FirstExcursion
