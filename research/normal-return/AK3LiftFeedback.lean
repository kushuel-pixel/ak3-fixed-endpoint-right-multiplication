import AK3LiftPowerRepair
import AK3TerminalLift

/-! Detect the deep-return error by a non-affine five-point action. Count the
right multiplications forced by its transport, and give a sharp local repair. -/
namespace AK3.Lift.Feedback
open Verify.AtomicSemantics AK3.SSeven AK3.SSeven.Endpoint AK3.Lift.DeepReturn
open scoped commutatorElement
set_option maxRecDepth 16000
abbrev P := Equiv.Perm (Fin 5)

private def px : P := Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
private def py : P := Equiv.swap 0 1 * px
def probe : F →* P := FreeGroup.lift fun i => if i = 0 then px else py
private def seedError : P := Equiv.swap 0 4 * Equiv.swap 4 1 * Equiv.swap 1 3 * Equiv.swap 3 2
private theorem probe_liftY : probe liftY = seedError := by decide +kernel
private theorem probe_liftX : probe liftX = px := by
  simp only [liftX,map_mul,map_inv,map_zpow,map_pow,probe_liftY]
  decide +kernel

theorem probe_depth (n : ℕ) : probe (depthWord n) = seedError := by
  induction n with
  | zero => exact probe_liftY
  | succ n ih =>
    rw [depthWord,map_commutatorElement,map_inv,map_pow,ih,probe_liftX]
    decide +kernel

def near (n : ℕ) := mixed n * (e * depthWord n) * (mixed n)⁻¹

/-- Exact order from a finite list of powers (no computation of a noncomputable orderOf). -/
private theorem exact_order {z : P} {d : ℕ} (hd : 0 < d) (h : z^d = 1)
    (hsmall : ∀ i : Fin d, i.val ≠ 0 → z^i.val ≠ 1) : orderOf z = d :=
  (orderOf_eq_iff hd).mpr ⟨h,fun m hm hmpos => hsmall ⟨m,hm⟩ (Nat.ne_of_gt hmpos)⟩

theorem exit_orders (n : ℕ) : orderOf (probe (e * depthWord n)) = 4 ∧ orderOf (probe e) = 6 := by
  rw [map_mul,probe_depth]
  constructor <;> apply exact_order (by decide) (by decide +kernel) <;> decide +kernel

private def phase (right : Bool) (z : GroupState) : F :=
  if right then z.2 else z.1
private def inc (right : Bool) := if right then bInc else aInc
private def count (right : Bool) := if right then bCount else aCount
private def degree (χ : F →* Multiplicative ℤ) (z : F) := (χ z).toAdd
private theorem degree_mul (χ : F →* Multiplicative ℤ) (a b : F) :
    degree χ (a*b) = degree χ a + degree χ b :=
  congrArg Multiplicative.toAdd (map_mul χ a b)
private theorem degree_inv (χ : F →* Multiplicative ℤ) (a : F) :
    degree χ a⁻¹ = -degree χ a := congrArg Multiplicative.toAdd (map_inv χ a)

/-- Before the first counted move the watched exponent is zero and the other
is a unit. After exactly one counted move the watched exponent is nonzero. -/
private def guard (ψ : F →* P) (right : Bool) (χ : F →* Multiplicative ℤ) (d : ℕ) (p : GroupState) : ℕ → Prop
  | 0 => (degree χ (phase (!right) p) = 1 ∨ degree χ (phase (!right) p) = -1) ∧
         degree χ (phase right p) = 0 ∧ (ψ (phase right p))^d = 1
  | 1 => degree χ (phase right p) ≠ 0
  | _ => True

private theorem inverse_conj_pow (u v : P) (d : ℕ) : (u⁻¹*v*u)^d = u⁻¹*v^d*u := by
  simpa only [inv_inv] using (conj_pow (a := u⁻¹) (b := v) (i := d))

private theorem guard_step (ψ : F →* P) (right : Bool) (χ : F →* Multiplicative ℤ) (d : ℕ)
    (p : GroupState) (m : Move) (i : ℕ) (hi : guard ψ right χ d p i) :
    guard ψ right χ d (groupStep m p) (i + inc right m) := by
  obtain ⟨a,b⟩ := p
  rcases i with _|(_|i)
  · cases right <;> cases m <;>
      simp_all [guard,phase,inc,aInc,bInc,groupStep,degree_mul,degree_inv,
        Verify.X,Verify.Y,conj_pow,inverse_conj_pow,inv_pow,add_assoc] <;> omega
  · cases right <;> cases m <;>
      simp_all [guard,phase,inc,aInc,bInc,groupStep,degree_mul,degree_inv,
        Verify.X,Verify.Y,add_assoc]
  · cases right <;> cases m <;> trivial

private theorem guard_run (ψ : F →* P) (right : Bool) (χ : F →* Multiplicative ℤ) (d : ℕ)
    (ms : List Move) (p : GroupState) (i : ℕ) (hi : guard ψ right χ d p i) :
    guard ψ right χ d (groupRun ms p) (i + count right ms) := by
  induction ms generalizing p i with
  | nil => cases right <;> simpa [count,aCount,bCount,groupRun] using hi
  | cons m ms ih =>
    have h := ih _ _ (guard_step ψ right χ d p m i hi)
    cases right <;> simpa only [count,inc,Bool.false_eq_true,↓reduceIte,groupRun,
      aCount,bCount,Nat.add_assoc] using h

private theorem needs_two (ψ : F →* P) (right : Bool) (χ : F →* Multiplicative ℤ) (d : ℕ)
    (ms : List Move) (p : GroupState) (hi : guard ψ right χ d p 0)
    (hz : degree χ (phase right (groupRun ms p)) = 0)
    (hp : (ψ (phase right (groupRun ms p)))^d ≠ 1) :
    2 ≤ count right ms := by
  have h := guard_run ψ right χ d ms p 0 hi
  simp only [Nat.zero_add] at h
  by_contra! small
  have hc : count right ms = 0 ∨ count right ms = 1 := by omega
  rcases hc with h₀|h₁
  · rw [h₀] at h; exact hp h.2.2
  · rw [h₁] at h; exact h hz

/-- A second-row period incompatible with the target, plus the exponent
return to zero, forces two writes into that row. -/
theorem two_second_writes (ψ : F →* P) (d : ℕ) (ms : List Move) (p : GroupState)
    (first : (yExp p.1).toAdd = 1 ∨ (yExp p.1).toAdd = -1)
    (zero : (yExp p.2).toAdd = 0) (period : (ψ p.2)^d = 1)
    (ends_zero : (yExp (groupRun ms p).2).toAdd = 0)
    (ends_period : (ψ (groupRun ms p).2)^d ≠ 1) : 2 ≤ bCount ms :=
  needs_two ψ true yExp d ms p ⟨first,zero,period⟩ ends_zero ends_period

private theorem depth_y (n : ℕ) : yExp (depthWord n) = 1 := by
  have hr : yExp r = 1 := by change ey r = 0; exact ey_r
  have incl : R ≤ yExp.ker := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hr)
  exact incl ((R.lowerCentralSeries_le_self n) (depthWord_mem n))

private theorem e_y : yExp e = 1 := by rw [e_form]; decide +kernel

def before (n : ℕ) (g : F) : GroupState := (f,g*(e*depthWord n)*g⁻¹)

/-- Arbitrary conjugation of the second row before the local repair is allowed;
all 14 moves, including changes to the first row, are allowed during it. -/
theorem exit_repair_needs_two (n : ℕ) (g : F) (ms : List Move)
    (hy : yExp (groupRun ms (before n g)).2 = yExp e)
    (hp : probe (groupRun ms (before n g)).2 = probe e) : 2 ≤ bCount ms := by
  apply needs_two probe true yExp 4 ms (before n g)
  · refine ⟨Or.inr ey_f, ?_, ?_⟩
    · change (yExp (g*(e*depthWord n)*g⁻¹)).toAdd = 0
      simp [e_y,depth_y]
    · change (probe (g*(e*depthWord n)*g⁻¹))^4 = 1
      have h : (probe (e*depthWord n))^4 = 1 := by rw [← (exit_orders n).1]; exact pow_orderOf_eq_one _
      simpa only [map_mul,map_inv,conj_pow] using
        (show probe g * (probe (e*depthWord n))^4 * (probe g)⁻¹ = 1 by rw [h]; simp)
  · change (yExp (groupRun ms (before n g)).2).toAdd = 0
    rw [hy,e_y]; rfl
  · change (probe (groupRun ms (before n g)).2)^4 ≠ 1
    rw [hp]; decide +kernel

/-- The starting pair itself has the same two-move necessity at the short exit. -/
theorem start_to_exit_needs_two (ms : List Move)
    (hit : wordRun ms Endpoints.start = targetPair) : 2 ≤ bCount ms := by
  have eq := (eval_wordRun ms Endpoints.start).symm.trans (congrArg evalState hit)
  apply needs_two probe true yExp 4 ms (evalState Endpoints.start)
  · exact ⟨Or.inr ey_f,ey_r,by decide +kernel⟩
  · rw [eq]; change (yExp e).toAdd = 0; rw [e_y]; rfl
  · rw [eq]; change (probe e)^4 ≠ 1; decide +kernel

/-- A commutator of two depth words; the three older finite images send both
factors to translations, but in the new action they do not commute. -/
def hidden (n : ℕ) := ⁅depthWord n,Y*depthWord n*Y⁻¹⁆
private abbrev w := Y⁻¹*X⁻¹
abbrev old (n : ℕ) := (π n).prod threeTests
def combined (n : ℕ) := (old n).prod probe

private theorem old_hidden (n : ℕ) : old n (hidden n) = 1 := by
  have hz : π n (depthWord n) = 1 := (QuotientGroup.eq_one_iff _).mpr (depthWord_mem n)
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · change π n (hidden n) = 1
    simp [hidden,hz]
  · change seven (hidden n) = 1
    simp only [hidden,map_commutatorElement,map_mul,map_inv,seven_depthWord]; decide +kernel
  · change five (hidden n) = 1
    simp only [hidden,map_commutatorElement,map_mul,map_inv,five_depthWord]
    group
  · change ten (hidden n) = 1
    rcases ten_depthWord n with h|h <;>
      simp only [hidden,map_commutatorElement,map_mul,map_inv,h] <;> decide +kernel

/-- Product of a conjugate of f and a conjugate of f inverse. -/
def addition (n : ℕ) := w*f*w⁻¹ * ((w*hidden n)*f⁻¹*(w*hidden n)⁻¹)

theorem repaired_exit_y (n : ℕ) : yExp (near n * addition n) = 1 := by
  apply Multiplicative.toAdd.injective
  simp only [near,addition,map_mul,map_inv,depth_y,e_y,toAdd_mul,
    toAdd_inv,toAdd_one]
  abel

private def firstExit : P := Equiv.swap 1 4 * Equiv.swap 4 2
private def secondExit : P := firstExit * Equiv.swap 2 3
private theorem probe_near_value (n : ℕ) : probe (near n) = secondExit := by
  simp only [near,mixed,map_mul,map_inv,map_pow,map_zpow,probe_depth]
  decide +kernel

private theorem corrected_image (n : ℕ) : combined n (near n * addition n) = combined n e := by
  apply Prod.ext
  · change old n (near n * addition n) = old n e
    rw [map_mul,show old n (near n) = old n e from mixed_exit_image n]
    simp only [addition,map_mul,map_inv,old_hidden]
    group
  · change probe (near n * addition n) = probe e
    rw [map_mul,probe_near_value]
    simp only [addition,hidden,map_mul,map_inv,map_commutatorElement,probe_depth]
    decide +kernel

private def turn (z : F) := AK3.Terminal.conjugateIds true z.toWord

private theorem turn_run (z a b : F) : groupRun (turn z) (a,b) = (a,z*b*z⁻¹) := by
  unfold turn
  rw [RawCN.c_run _ (Terminal.ids_only true _)]
  simp [RawCN.conjOf,Terminal.ids_right,RestartExit.lastBlock,FreeGroup.mk_toWord]

private theorem counts_append (p t : List Move) :
    aCount (p++t) = aCount p + aCount t ∧ bCount (p++t) = bCount p + bCount t := by
  induction p with
  | nil => simp [aCount,bCount]
  | cons m p ih => simp [aCount,bCount,ih.1,ih.2,Nat.add_assoc]

private theorem counts_turn (z : F) : aCount (turn z) = 0 ∧ bCount (turn z) = 0 := by
  suffices h : ∀ cs, RawCN.COnly cs → aCount cs = 0 ∧ bCount cs = 0 from h _ (Terminal.ids_only _ _)
  intro cs
  induction cs with
  | nil => simp [aCount,bCount]
  | cons m cs ih =>
    intro hc
    have hm := hc m (List.mem_cons_self ..)
    obtain ⟨ha,hb⟩ := ih (fun a h => hc a (List.mem_cons_of_mem _ h))
    cases m <;> simp_all [moveId,aCount,bCount,aInc,bInc]

def repair (n : ℕ) : List Move :=
  turn w⁻¹ ++ [.m4] ++ turn (hidden n)⁻¹ ++ [.m5] ++ turn (w*hidden n)

theorem repair_exact (n : ℕ) :
    groupRun (repair n) (f,near n) = (f,near n * addition n) ∧
    aCount (repair n) = 0 ∧ bCount (repair n) = 2 := by
  constructor
  · simp only [repair,Class31Route.groupRun_append,turn_run,groupRun,groupStep,inv_inv]
    apply Prod.ext
    · rfl
    · change w*hidden n * (((hidden n)⁻¹ * ((w⁻¹ * near n * w) * f) * hidden n) * f⁻¹) * (w*hidden n)⁻¹ = near n * addition n
      unfold addition w
      group
  · simp only [repair,(counts_append _ _).1,(counts_append _ _).2,(counts_turn _).1,
      (counts_turn _).2,aCount,bCount,aInc,bInc]; decide

/-- The sharp local cost for the listed tests: two row-two multiplications
suffice together, while fewer cannot satisfy even the necessary y and probe data. -/
theorem repair_hits_all (n : ℕ) :
    project (combined n) (groupRun (repair n) (f,near n)) = project (combined n) (f,e) := by
  rw [(repair_exact n).1]
  exact Prod.ext rfl (corrected_image n)

/-- The degree test used in the lower bound already factors through the depth quotient. -/
theorem combined_repair_needs_two (n : ℕ) (ms : List Move)
    (hit : project (combined n) (groupRun ms (f,near n)) = project (combined n) (f,e)) :
    2 ≤ bCount ms := by
  have hr : yExp r = 1 := by change ey r = 0; exact ey_r
  have incl : R ≤ yExp.ker := Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hr)
  let degreeMap := QuotientGroup.lift (layer n) yExp ((R.lowerCentralSeries_le_self n).trans incl)
  apply exit_repair_needs_two n (mixed n)
  · exact congrArg (fun p => degreeMap p.2.1.1) hit
  · exact congrArg (fun p => p.2.2) hit

theorem corrected_endpoint (n : ℕ) : ∃ ms : List Move,
    project (combined n) (evalState (wordRun ms Endpoints.start)) =
      project (combined n) (evalState inputPair) := by
  obtain ⟨pre,hpre⟩ := finite_depth_exit n
  obtain ⟨fix,hfix⟩ := Class31Map.conj_second (mixed n) f (e*depthWord n)
  have he : evalState (wordRun (pre ++ fix) Endpoints.start) = (f,near n) := by
    rw [raw_append,eval_wordRun,hpre]; exact hfix
  have hit : project (combined n) (evalState (wordRun ((pre ++ fix) ++ repair n) Endpoints.start)) =
      project (combined n) (evalState targetPair) := by
    rw [raw_append,eval_wordRun,he]; exact repair_hits_all n
  refine ⟨((pre ++ fix) ++ repair n) ++ backwardMoves, ?_⟩
  rw [raw_append,project_wordRun,hit,← project_wordRun,backward_exact]

/-- Run the 62 official moves before repairing the second-row discrepancy. -/
def afterSuffix (n : ℕ) := groupRun backwardMoves (f,near n)

private def observedFirst : P := Equiv.swap 0 3 * Equiv.swap 1 2
private def targetFirst : P := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3 * Equiv.swap 3 4

private theorem after_first (n : ℕ) : probe (afterSuffix n).1 = observedFirst := by
  change (project probe (groupRun backwardMoves (f,near n))).1 = _
  rw [project_run]
  change (imageRun px py backwardMoves (probe f, probe (near n))).1 = _
  rw [probe_near_value, show probe f = firstExit by decide +kernel]
  decide +kernel

private theorem target_first : probe (evalState inputPair).1 = targetFirst := by
  rw [← backward_exact]
  change (project probe (evalState (wordRun backwardMoves targetPair))).1 = _
  rw [project_wordRun]
  change (imageRun px py backwardMoves (probe f, probe e)).1 = _
  rw [show probe f = firstExit by decide +kernel,
    show probe e = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 3 4 by decide +kernel]
  decide +kernel

theorem transported_orders (n : ℕ) :
    orderOf (probe (afterSuffix n).1) = 2 ∧ orderOf (probe (evalState inputPair).1) = 5 := by
  rw [after_first,target_first]
  constructor <;> apply exact_order (by decide) (by decide +kernel) <;> decide +kernel

private def xExp : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then 1 else 0)

private theorem after_degrees (n : ℕ) :
    project xExp (afterSuffix n) = project xExp (evalState inputPair) := by
  have hk : xExp (depthWord n) = 1 := by
    cases n with
    | zero => change xExp (d*(X⁻¹*d⁻¹*X)) = 1; simp [mul_comm,mul_assoc,mul_left_comm]
    | succ n => simp [depthWord,commutatorElement_def,mul_comm,mul_assoc,mul_left_comm]
  have h : project xExp (f,near n) = project xExp (evalState targetPair) := by
    refine Prod.ext ?_ ?_
    · rfl
    change xExp (near n) = xExp e
    simp [near,hk,mul_comm]
  rw [afterSuffix,project_run,h,← project_wordRun,backward_exact]

set_option maxHeartbeats 1200000 in
/-- With the repair postponed until after the fixed suffix, every exact correction
uses at least two multiplications into the first row. -/
theorem postponed_repair_needs_two (n : ℕ) (ms : List Move)
    (hit : groupRun ms (afterSuffix n) = evalState inputPair) : 2 ≤ aCount ms := by
  apply needs_two probe false xExp 2 ms (afterSuffix n)
  · have h := after_degrees n
    refine ⟨Or.inl ?_, ?_, ?_⟩
    · exact (congrArg (fun p => Multiplicative.toAdd p.2) h).trans ex_b
    · exact (congrArg (fun p => Multiplicative.toAdd p.1) h).trans ex_a
    · change (probe (afterSuffix n).1)^2 = 1
      rw [after_first]; decide +kernel
  · rw [hit]; exact ex_a
  · rw [hit]; change (probe (evalState inputPair).1)^2 ≠ 1
    rw [target_first]; decide +kernel

/-- In the fixed suffix the first two moves invert the first row twice.
The third writes the inverse of the second into the first. -/
theorem third_step_exposes {G : Type*} [Group G] (x y a b c : G) (different : b ≠ c) :
    (imageRun x y (backwardMoves.take 3) (a,b)).1 ≠
      (imageRun x y (backwardMoves.take 3) (a,c)).1 := by
  change a⁻¹⁻¹*b⁻¹ ≠ a⁻¹⁻¹*c⁻¹
  simpa using different

/-- On eleven points f acts trivially, so appending any element of its normal
closure to the second row cannot remove the residual discrepancy. -/
private def elevenX : Equiv.Perm (Fin 11) where
  toFun t := 9*t
  invFun t := 5*t
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def elevenY : Equiv.Perm (Fin 11) where
  toFun t := t+1
  invFun t := t-1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def eleven : F →* Equiv.Perm (Fin 11) := FreeGroup.lift fun i => if i = 0 then elevenX else elevenY

private theorem kills_first : fNormal ≤ eleven.ker :=
  Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (show eleven f = 1 by decide +kernel))

private theorem eleven_depth (n : ℕ) : eleven (depthWord n) = eleven Y := by
  let factor := QuotientGroup.lift fNormal eleven kills_first
  exact congrArg factor (depthWord_image n)

theorem eleven_at_zero (n : ℕ) (z : F) (hz : z ∈ fNormal) :
    eleven (near n * z) 0 = 9 ∧ eleven e 0 = 5 := by
  have h : eleven z = 1 := kills_first hz
  simp only [near,mixed,map_mul,map_inv,map_pow,map_zpow,h,eleven_depth,mul_one]
  decide +kernel

theorem remaining_error (n : ℕ) (z : F) (hz : z ∈ fNormal) :
    eleven (near n * z) ≠ eleven e := by
  obtain ⟨actual,target⟩ := eleven_at_zero n z hz
  intro hit
  rw [hit,target] at actual
  contradiction

theorem corrected_still_misses (n : ℕ) (pre : List Move)
    (hp : evalState (wordRun pre Endpoints.start) = (f,near n)) :
    project eleven (evalState (wordRun ((pre ++ repair n) ++ backwardMoves) Endpoints.start)) ≠
      project eleven (evalState inputPair) := by
  intro hit
  rw [raw_append, ← backward_exact] at hit
  have eq := image_suffix_injective _ eleven backwardMoves _ _ hit
  rw [raw_append,eval_wordRun,hp,(repair_exact n).1] at eq
  have hf : f ∈ fNormal := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have hz : addition n ∈ fNormal := fNormal.mul_mem
    (Subgroup.Normal.conj_mem inferInstance _ hf w)
    (Subgroup.Normal.conj_mem inferInstance _ (fNormal.inv_mem hf) (w*hidden n))
  exact remaining_error n _ hz (congrArg Prod.snd eq)

open Lean in
run_cmd do
  for n in [``probe_depth, ``exit_orders, ``start_to_exit_needs_two, ``exit_repair_needs_two,
      ``combined_repair_needs_two, ``repair_exact, ``repair_hits_all, ``corrected_endpoint,
      ``third_step_exposes, ``transported_orders, ``postponed_repair_needs_two,
      ``remaining_error, ``corrected_still_misses] do
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"

end AK3.Lift.Feedback
