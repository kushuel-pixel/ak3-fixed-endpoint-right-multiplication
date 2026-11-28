import AK3LiftFirstExcursion

/-! A conjugacy constraint at the row multiplications after move 13, a path
through both five-point tests, and a lower bound on the remaining return. -/
namespace AK3.Lift.RepairFrame
open Verify.AtomicSemantics AK3.SSeven.Endpoint AK3.Lift.DeepReturn AK3.Lift.FirstExcursion
set_option maxRecDepth 20000

private abbrev P := Equiv.Perm (Fin 5)
private abbrev ρ := EarlyTurn.other
private abbrev state (ms : List Move) := groupRun ms (f,r)
private abbrev a := ρ (state thirteen).1
private abbrev b := ρ (state thirteen).2
private def signed {G : Type*} [Group G] (neg : Bool) (z : G) := if neg then z⁻¹ else z

/-- Representatives of the twelve possible conjugates of the second five-cycle.
Closure is checked against both generators and their inverses. -/
private def frames : Fin 12 → F :=
  ![1,X,X⁻¹,Y⁻¹,Y*X⁻¹,X⁻¹*Y⁻¹,Y⁻¹^2,Y*X⁻¹*Y⁻¹,Y⁻¹*X⁻¹*Y⁻¹,
    Y^2*X⁻¹*Y⁻¹,Y⁻¹^2*X⁻¹*Y⁻¹,X*Y^2*X⁻¹*Y⁻¹]
private def cycle (i : Fin 12) := MulAut.conj (ρ (frames i)) b
private def permutes (w : F) := ∀ i, ∃ j, MulAut.conj (ρ w) (cycle i) = cycle j

private theorem orbit_closed (w : F) : permutes w := by
  induction w using FreeGroup.induction_on with
  | one => intro i; exact ⟨i,by simp⟩
  | of k => unfold permutes; fin_cases k <;> decide +kernel
  | inv_of k _ => unfold permutes; fin_cases k <;> decide +kernel
  | mul u v hu hv =>
    intro i
    obtain ⟨j,hj⟩ := hv i
    obtain ⟨k,hk⟩ := hu j
    exact ⟨k,by simpa only [map_mul,MulAut.mul_apply] using
      (congrArg (MulAut.conj (ρ u)) hj).trans hk⟩

private theorem gate_table : ∀ (i : Fin 12) (sa sb : Bool),
    let z := signed sb (cycle i)
    (z * signed sa a)^5 = 1 → z = a^2 ∨ z = (a^2)⁻¹ := by decide +kernel

/-- Allow independent free-word conjugations and either sign before the next
second-row multiplication. A product of order five forces the second factor
from the second row to be a signed square of the unsigned first-row cycle. -/
theorem period_five_forces_square (u v : F) (sa sb : Bool) :
    let A := MulAut.conj (ρ u) a
    let B := MulAut.conj (ρ v) (signed sb b)
    (B * signed sa A)^5 = 1 → B = A^2 ∨ B = (A^2)⁻¹ := by
  let h := MulAut.conj (ρ u)
  obtain ⟨i,hi⟩ := orbit_closed (u⁻¹*v) 0
  have hb : cycle 0 = b := by decide +kernel
  rw [hb] at hi
  have aligned : MulAut.conj (ρ v) b = h (cycle i) := by
    rw [← hi]
    simp [h,MulAut.conj_apply,mul_assoc]
  have alignSigned : MulAut.conj (ρ v) (signed sb b) = h (signed sb (cycle i)) := by
    cases sb
    · exact aligned
    · exact (map_inv _ _).trans ((congrArg Inv.inv aligned).trans (map_inv h _).symm)
  have alignFirst : signed sa (h a) = h (signed sa a) := by cases sa <;> simp [signed]
  change (MulAut.conj (ρ v) (signed sb b) * signed sa (h a))^5 = 1 → _
  rw [alignSigned,alignFirst,← map_mul,← map_pow,← map_one h]
  intro hp
  rcases gate_table i sa sb (h.injective hp) with hp|hp
  · exact Or.inl (by rw [hp,map_pow])
  · exact Or.inr (by rw [hp,map_inv,map_pow])

private theorem stay_in {G : Type*} [Group G] (φ : F →* G) (H : Subgroup G) (p : GroupState) (ms : List Move)
    (hm : ∀ m ∈ ms, moveId m < 6) (hu : φ p.1 ∈ H) (hv : φ p.2 ∈ H) :
    φ (groupRun ms p).1 ∈ H ∧ φ (groupRun ms p).2 ∈ H := by
  induction ms generalizing p with
  | nil => exact ⟨hu,hv⟩
  | cons m ms ih =>
    have ok := hm m (List.mem_cons_self ..)
    have tail := fun n (h : n ∈ ms) => hm n (List.mem_cons_of_mem _ h)
    apply ih (groupStep m p) tail <;> cases m <;>
      simp_all [moveId,groupStep,H.mul_mem]

/-- After both rows enter the same cyclic group of order five, any sequence
of inversions and row multiplications keeps the first image away from its target. -/
theorem cyclic_trap (c : P) (hc : orderOf c = 5) (p : GroupState)
    (ha : ρ p.1 ∈ Subgroup.zpowers c) (hb : ρ p.2 ∈ Subgroup.zpowers c)
    (ms : List Move) (hm : ∀ m ∈ ms, moveId m < 6) :
    ρ (groupRun ms p).1 ≠ ρ f := by
  intro eq
  have hd := orderOf_dvd_of_mem_zpowers (stay_in ρ _ _ _ hm ha hb).1
  have target : orderOf (ρ f) = 3 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  rw [eq,target,hc] at hd
  exact (by decide : ¬(3 ∣ (5 : ℕ))) hd

/-- Flip only the sign of the old move 17, keeping the sixteen preceding moves. -/
theorem sign_only :
    orderOf (ρ (state (eighteen.take 16 ++ [.m4])).2) = 2 ∧
    orderOf (ρ (state (eighteen.take 16 ++ [.m5])).2) = 3 := by
  exact ⟨orderOf_eq_prime (by decide +kernel) (by decide +kernel),
    orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩

def route := thirteen ++ [.m11,.m12,.m10,.m13,.m13,.m4,.m6,.m6,.m2,.m9,.m9,.m12,.m11,.m12]

private def fixedAt : Fin 19 → ℚ :=
  ![32/3,29/3,29/4,25/4,75/16,25/4,29/4,87/16,71/16,55/16,
    -127/64,-127/64,-127/64,-127/64,-127/64,-127/64,-63/64,-21/16,-5/16]

private def degrees (p : GroupState) := ((ex p.1,ey p.1),(ex p.2,ey p.2))

theorem both_tests :
    route.length = 27 ∧
    project Polygon.periodTest (state route) = project Polygon.periodTest (f,e) ∧
    project ρ (state route) = project ρ (f,e) ∧
    degrees (state route) = degrees (f,e) ∧
    (∀ i : Fin 28, orderOf (Polygon.periodTest (state (route.take i.val)).2) = 2) ∧
    (∀ i : Fin 19, orderOf (ρ (state (route.take (9+i.val))).2) = 5 ∧
                   HasFixed (action (state (route.take (9+i.val))).2)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have two : ∀ i : Fin 28,
      let z := Polygon.periodTest (state (route.take i.val)).2
      z^2 = 1 ∧ z ≠ 1 := by decide +kernel
  have five : ∀ i : Fin 19,
      let z := ρ (state (route.take (9+i.val))).2
      z^5 = 1 ∧ z ≠ 1 := by decide +kernel
  have fixed : ∀ i : Fin 19,
      action (state (route.take (9+i.val))).2 (fixedAt i,false) = (fixedAt i,false) := by
    decide +kernel
  exact ⟨rfl,by decide +kernel,by decide +kernel,by decide +kernel,
    fun i => orderOf_eq_prime (two i).1 (two i).2,
    fun i => ⟨orderOf_eq_prime (five i).1 (five i).2,⟨_,fixed i⟩⟩⟩

/-- The middle conjugation breaks commutation before the first-row write. -/
theorem relative_turn :
    Commute (ρ (state (route.take 19)).1) (ρ (state (route.take 19)).2) ∧
    ¬Commute (ρ (state (route.take 20)).1) (ρ (state (route.take 20)).2) ∧
    orderOf (ρ (state (route.take 22)).1) = 3 := by
  refine ⟨?_,?_,orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩ <;>
    unfold Commute SemiconjBy <;> decide +kernel

theorem first_displacement : action (state route).1 (0,false) = (-511/192,true) := by decide +kernel

private theorem affine_coordinate (w : F) :
    ∃ a c : ℚ, ∀ p : Point, (action w p).1 = a*p.1+c := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨1,0,fun p => by simp⟩
  | of i =>
    fin_cases i
    · refine ⟨3/4,0,fun p => ?_⟩
      change 3*p.1/4 = _
      ring
    · refine ⟨1,1,fun p => ?_⟩
      change p.1+1 = _
      ring
  | inv_of i _ =>
    fin_cases i
    · refine ⟨4/3,0,fun p => ?_⟩
      change 4*p.1/3 = _
      ring
    · refine ⟨1,-1,fun p => ?_⟩
      change p.1-1 = _
      ring
  | mul u v hu hv =>
    obtain ⟨a,c,h⟩ := hu
    obtain ⟨b,d,k⟩ := hv
    exact ⟨a*b,a*d+c,fun p => by rw [map_mul,Equiv.Perm.mul_apply,h,k]; ring⟩

theorem first_translation (p : Point) : (action (state route).1 p).1 = p.1-511/192 := by
  obtain ⟨a,c,h⟩ := affine_coordinate (state route).1
  have h₀ := h (0,false)
  have h₁ := h (1,false)
  rw [first_displacement] at h₀
  have val : (action (state route).1 (1,false)).1 = -319/192 := by decide +kernel
  rw [val] at h₁
  change -511/192 = a*0+c at h₀
  change -319/192 = a*1+c at h₁
  rw [h,show a=1 by linarith,show c= -511/192 by linarith]
  ring

def CommonFixed (s : GroupState) := ∃ p : Point, action s.1 p = p ∧ action s.2 p = p

private theorem keeps_common (m : Move) (s : GroupState) (hm : moveId m < 6) :
    CommonFixed s → CommonFixed (groupStep m s) := by
  rintro ⟨p,ha,hb⟩
  let H := MulAction.stabilizer (Equiv.Perm Point) p
  exact ⟨p,stay_in action H s [m] (by simpa using hm) ha hb⟩

/-- At the first common fixed point, a single-row conjugation aligns two
previously disjoint, individually nonempty fixed-point sets. -/
theorem common_crossing (p : GroupState) (ms : List Move) (before : ¬CommonFixed p)
    (after : CommonFixed (groupRun ms p)) :
    ∃ l m tail, ms = l ++ m :: tail ∧ 6 ≤ moveId m ∧
      (∀ i, ¬CommonFixed (groupRun (l.take i) p)) ∧
      HasFixed (action (groupRun l p).1) ∧ HasFixed (action (groupRun l p).2) ∧
      CommonFixed (groupStep m (groupRun l p)) := by
  obtain ⟨l,m,tail,eq,earlier,found⟩ := first_gain CommonFixed ms p before after
  have disjoint : ¬CommonFixed (groupRun l p) := by simpa using earlier l.length
  have conjMove : 6 ≤ moveId m := by
    by_contra! small
    have undo : moveId (Class31Route.undoMove m) < 6 := by
      cases m <;> simp_all [Class31Route.undoMove,moveId]
    have h := keeps_common _ _ undo found
    rw [Class31Route.undoStep] at h
    exact disjoint h
  obtain ⟨q,h₁,h₂⟩ := found
  have hA : HasFixed (action (groupStep m (groupRun l p)).1) := ⟨q,h₁⟩
  have hB : HasFixed (action (groupStep m (groupRun l p)).2) := ⟨q,h₂⟩
  refine ⟨l,m,tail,eq,conjMove,earlier,?_,?_,q,h₁,h₂⟩ <;>
    cases m <;> simp_all [moveId,groupStep,Verify.X,Verify.Y,fixed_conj,fixed_rev_conj]

theorem route_first_no_fixed : ¬HasFixed (action (state route).1) := by
  rintro ⟨p,h⟩
  have impossible := congrArg Prod.fst h
  rw [first_translation] at impossible
  linarith

theorem short_exit_common : CommonFixed (f,e) := by
  obtain ⟨p,hp⟩ := e_has_fixed
  exact ⟨p,by simp [action_f],hp⟩

private theorem fixed_without_first_write (ms : List Move) (p : GroupState) (hz : aCount ms = 0) :
    HasFixed (action (groupRun ms p).1) ↔ HasFixed (action p.1) := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := Nat.add_eq_zero_iff.mp hz
    rw [groupRun,ih _ ht]
    cases m <;> simp_all [aInc,groupStep,Verify.X,Verify.Y,fixed_inv,fixed_conj,fixed_rev_conj]

/-- On any continuation from the 27-move state to the exact short exit, a
first-row write must come both before and after the first common fixed point. -/
theorem ordered_return (ms : List Move) (hit : groupRun ms (state route) = (f,e)) :
    ∃ l m tail, ms = l ++ m :: tail ∧ 6 ≤ moveId m ∧
      0 < aCount l ∧ 0 < aCount tail ∧
      (∀ i, ¬CommonFixed (groupRun (l.take i) (state route))) ∧
      CommonFixed (groupStep m (groupRun l (state route))) := by
  have before : ¬CommonFixed (state route) := fun ⟨q,h,_⟩ => route_first_no_fixed ⟨q,h⟩
  obtain ⟨l,m,tail,eq,conjMove,earlier,ha,hb,found⟩ :=
    common_crossing _ ms before (hit ▸ short_exit_common)
  have moved : action (groupRun l (state route)).1 ≠ 1 := by
    intro h
    obtain ⟨q,hq⟩ := hb
    exact earlier l.length (by simpa only [List.take_length] using
      (show CommonFixed (groupRun l (state route)) from ⟨q,by rw [h]; rfl,hq⟩))
  have noA : aCount [m] = 0 := by cases m <;> simp_all [moveId,aCount,aInc]
  have stillMoved : action (groupStep m (groupRun l (state route))).1 ≠ 1 :=
    fun h => moved ((first_unchanged [m] _ noA).mp h)
  refine ⟨l,m,tail,eq,conjMove,?_,?_,earlier,found⟩
  · by_contra! hz
    exact route_first_no_fixed ((fixed_without_first_write _ _ (by omega)).mp ha)
  · by_contra! hz
    rw [eq,Class31Route.groupRun_append,groupRun] at hit
    apply stillMoved
    apply (first_unchanged tail _ (by omega)).mp
    rw [hit]
    exact action_f

/-- With zero first-row writes its image stays nontrivial. With exactly one
first-row write its x exponent becomes a unit and cannot return to zero. -/
private def guard (p : GroupState) : ℕ → Prop
  | 0 => action p.1 ≠ 1 ∧ ex p.1 = 0 ∧ (ex p.2 = 1 ∨ ex p.2 = -1)
  | 1 => ex p.1 ≠ 0
  | _ => True

private theorem guard_step (m : Move) (p : GroupState) (n : ℕ) (h : guard p n) :
    guard (groupStep m p) (n+aInc m) := by
  obtain ⟨u,v⟩ := p
  rcases n with _|(_|n)
  · obtain ⟨moved,zero,plus|minus⟩ := h <;> cases m <;>
      simp_all [guard,groupStep,aInc,Verify.X,Verify.Y,ex,mul_eq_one_iff_eq_inv]
  · cases m <;> simp_all [guard,groupStep,aInc,Verify.X,Verify.Y]
  · cases m <;> trivial

private theorem guard_run (ms : List Move) (p : GroupState) (n : ℕ) (h : guard p n) :
    guard (groupRun ms p) (n+aCount ms) := by
  induction ms generalizing p n with
  | nil => simpa [groupRun,aCount] using h
  | cons m ms ih =>
    simpa only [groupRun,aCount,Nat.add_assoc] using ih _ _ (guard_step m p n h)

private theorem normal_x {w : F} (hw : w ∈ fNormal) : ex w = 0 := by
  let χ : F →* Multiplicative ℤ := FreeGroup.lift (fun i => Multiplicative.ofAdd (if i=0 then 1 else 0))
  have hf : χ f = 1 := ex_f
  have incl : fNormal ≤ χ.ker := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hf)
  exact incl hw

/-- Unrestricted future moves. The endpoint requirement is only that the first
row return to the normal closure, with no condition on the second row. -/
theorem return_needs_two (p : GroupState) (moved : action p.1 ≠ 1)
    (zero : ex p.1 = 0) (unit : ex p.2 = 1 ∨ ex p.2 = -1)
    (ms : List Move) (hit : (groupRun ms p).1 ∈ fNormal) : 2 ≤ aCount ms := by
  have hg := guard_run ms p 0 ⟨moved,zero,unit⟩
  simp only [Nat.zero_add] at hg
  by_contra! small
  rcases (show aCount ms = 0 ∨ aCount ms = 1 by omega) with h|h
  · rw [h] at hg; exact hg.1 (normal_killed hit)
  · rw [h] at hg; exact hg (normal_x hit)

theorem route_needs_two (ms : List Move) (hit : (groupRun ms (state route)).1 ∈ fNormal) :
    2 ≤ aCount ms := by
  apply return_needs_two _ _ (by decide +kernel) (Or.inl (by decide +kernel)) ms hit
  intro h
  have heq := congrArg (fun z : Equiv.Perm Point => z (0,false)) h
  rw [first_displacement] at heq
  exact (by decide +kernel : ((-511/192 : ℚ),true) ≠ (0,false)) heq

open Lean in
run_cmd do
  for name in [``period_five_forces_square, ``cyclic_trap, ``sign_only, ``both_tests,
      ``relative_turn, ``first_displacement, ``first_translation, ``route_first_no_fixed,
      ``common_crossing, ``short_exit_common, ``ordered_return,
      ``return_needs_two, ``route_needs_two] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"

end AK3.Lift.RepairFrame
