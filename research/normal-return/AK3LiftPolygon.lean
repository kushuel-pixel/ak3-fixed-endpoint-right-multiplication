import AK3LiftCrossing
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Correct the reflection test over the integer line. Reducing the same route
modulo any number of points then gives all the standard polygon tests. -/
namespace AK3.Lift.Polygon
open Verify.AtomicSemantics AK3.SSeven AK3.Lift.DeepReturn AK3.Lift.Feedback AK3.Lift.Crossing
open scoped commutatorElement
set_option maxRecDepth 16000

def adjuster : ℕ → F
  | 0 => ⁅r,f⁆
  | n+1 => ⁅r,adjuster n⁆

def correction (n : ℕ) := (adjuster n)^(180 * 3^n)
def corrected (n : ℕ) := correction n * exitWord n * (correction n)⁻¹

private theorem adjuster_layer (n : ℕ) : adjuster n ∈ layer n := by
  have hr : r ∈ R := Subgroup.subset_normalClosure (Set.mem_singleton _)
  induction n with
  | zero =>
    rw [layer,Subgroup.lowerCentralSeries_zero]
    simpa only [adjuster,commutatorElement_def,mul_assoc] using
      R.mul_mem hr (Subgroup.Normal.conj_mem inferInstance _ (R.inv_mem hr) f)
  | succ n ih =>
    rw [layer,Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator hr ih

theorem adjuster_trivial {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1) (n : ℕ) :
    φ (adjuster n) = 1 := by
  induction n with
  | zero => simp [adjuster,map_commutatorElement,hf]
  | succ n ih => simp [adjuster,map_commutatorElement,ih]

private theorem killed_by_180 {G : Type*} [Group G] (φ : F →* G) (n : ℕ)
    (h : ∀ a : G, a^180 = 1) : φ (correction n) = 1 := by
  rw [correction,map_pow,pow_mul,h,one_pow]

private theorem perm_pow (a : Equiv.Perm (Fin 5)) : a^180 = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one,← a.lcm_cycleType,Multiset.lcm_dvd]
  intro k hk
  have lo := a.two_le_of_mem_cycleType hk
  have hi : k ≤ 5 := (Multiset.le_sum_of_mem hk).trans a.sum_cycleType_le
  interval_cases k <;> decide

private theorem old_identity (n : ℕ) : combined n (correction n) = 1 := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)) ?_
  · change π n (correction n) = 1
    have hz : π n (adjuster n) = 1 := (QuotientGroup.eq_one_iff _).mpr (adjuster_layer n)
    rw [correction,map_pow,hz,one_pow]
  · change seven (correction n) = 1
    rw [correction,map_pow,adjuster_trivial seven (by decide +kernel),one_pow]
  · change five (correction n) = 1
    exact killed_by_180 _ _ perm_pow
  · change ten (correction n) = 1
    exact killed_by_180 _ _ (by decide +kernel)
  · change probe (correction n) = 1
    exact killed_by_180 _ _ perm_pow

theorem preserves_combined (n : ℕ) : combined n (corrected n) = combined n e := by
  simp only [corrected,map_mul,map_inv,old_identity,inv_one,one_mul,mul_one,preserves_tests]

theorem preserves_finite {G : Type*} [Group G] [Finite G] (φ : F →* G)
    (hf : φ f = 1) (n : ℕ) : φ (corrected n) = φ e := by
  simp only [corrected,correction,map_mul,map_inv,map_pow,adjuster_trivial φ hf,
    one_pow,inv_one,one_mul,mul_one,finite_crossing φ hf]

def polygon (m : ℕ) : F →* DihedralGroup m := FreeGroup.lift
  fun i => if i = 0 then DihedralGroup.sr 0 else DihedralGroup.r 1

private abbrev line := polygon 0
private def shift (n : ℕ) : ZMod 0 := -48 * (-6)^n

private theorem line_depth (n : ℕ) : line (depthWord n) = .r (shift n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [depthWord,map_commutatorElement,map_inv,map_pow,ih,
      show line liftX = .sr 490 by decide +kernel]
    simp only [commutatorElement_def,DihedralGroup.r_pow,DihedralGroup.inv_sr,DihedralGroup.sr_mul_r,
      DihedralGroup.sr_mul_sr,DihedralGroup.inv_r,DihedralGroup.r_mul_r,DihedralGroup.r.injEq]
    change _ = (-48:ZMod 0)*(-6)^(n+1)
    unfold shift
    rw [pow_succ]; ring

private theorem line_adjuster (n : ℕ) : line (adjuster n) = .r (14 * (-2:ZMod 0)^n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [adjuster,map_commutatorElement,ih,show line r = .sr 10 by decide +kernel]
    simp only [commutatorElement_def,DihedralGroup.sr_mul_r,DihedralGroup.inv_sr,
      DihedralGroup.sr_mul_sr,DihedralGroup.inv_r,DihedralGroup.r_mul_r,DihedralGroup.r.injEq]
    rw [pow_succ]; ring

private theorem line_exit (n : ℕ) : line (exitWord n) = .sr (2-105*shift n) := by
  have x : line X = .sr 0 := rfl
  have y : line Y = .r 1 := rfl
  have he : line e = .sr 2 := by decide +kernel
  have hi : line (Feedback.hidden n) = 1 := by
    simp only [Feedback.hidden,map_mul,map_inv,line_depth,y,commutatorElement_def,
      DihedralGroup.inv_r,DihedralGroup.r_mul_r,DihedralGroup.one_def,DihedralGroup.r.injEq]
    abel
  have ha : line (addition n) = 1 := by simp only [addition,map_mul,map_inv,hi]; group
  simp only [exitWord,near,bridge,mixed,map_mul,map_inv,map_pow,map_zpow,
    ha,mul_one,line_depth,x,he,commutatorElement_def,DihedralGroup.r_pow,DihedralGroup.r_zpow,
    DihedralGroup.inv_r,DihedralGroup.inv_sr,DihedralGroup.r_mul_r,DihedralGroup.sr_mul_r,
    DihedralGroup.r_mul_sr,DihedralGroup.sr_mul_sr,DihedralGroup.sr.injEq]
  ring

theorem line_hit (n : ℕ) : polygon 0 (corrected n) = polygon 0 e := by
  change line (corrected n) = line e
  rw [corrected,map_mul,map_mul,map_inv,correction,map_pow,line_adjuster,line_exit,
    show line e = .sr 2 by decide +kernel]
  simp only [DihedralGroup.r_pow,DihedralGroup.inv_r,DihedralGroup.r_mul_sr,
    DihedralGroup.sr_mul_r,DihedralGroup.sr.injEq]
  push_cast
  rw [shift,show (-6:ZMod 0)=(-2)*3 by decide,mul_pow]
  ring

private def indexMap (m : ℕ) := ZMod.castHom (dvd_zero m) (ZMod m)

private def reduceIndex (m : ℕ) : DihedralGroup 0 →* DihedralGroup m where
  toFun
    | .r i => .r (indexMap m i)
    | .sr i => .sr (indexMap m i)
  map_one' := congrArg DihedralGroup.r (map_zero (indexMap m))
  map_mul' a b := by cases a <;> cases b <;> simp

private theorem reduce_line (m : ℕ) : (reduceIndex m).comp line = polygon m := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · change DihedralGroup.sr (indexMap m (0+0)) = .sr (0+0)
    simp
  · change DihedralGroup.r (indexMap m (1+0)) = .r (1+0)
    simp

theorem polygon_hit (m n : ℕ) : polygon m (corrected n) = polygon m e := by
  rw [← reduce_line]
  exact congrArg (reduceIndex m) (line_hit n)

/-- The integer-line reflection fixes the exponent within this one-parameter
family, even allowing negative powers of the adjuster. -/
theorem unique_power (n : ℕ) (j : ℤ)
    (hit : polygon 0 ((adjuster n)^j * exitWord n * ((adjuster n)^j)⁻¹) = polygon 0 e) :
    j = (180 * 3^n : ℕ) := by
  have eq := hit.trans (line_hit n).symm
  change line ((adjuster n)^j * exitWord n * ((adjuster n)^j)⁻¹) =
    line (corrected n) at eq
  simp only [corrected,correction,map_mul,map_inv,map_zpow,map_pow,line_adjuster,line_exit,
    DihedralGroup.r_zpow,DihedralGroup.r_pow,DihedralGroup.inv_r,DihedralGroup.sr_mul_r,
    DihedralGroup.r_mul_sr,DihedralGroup.sr.injEq] at eq
  let z : ℤ := 14*(-2:ℤ)^n
  let offset : ℤ := 2-105*(-48*(-6:ℤ)^n)
  let t : ℤ := (180*3^n:ℕ)
  change offset-z*j + -(z*j) = offset-z*t + -(z*t) at eq
  have hz : z ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  exact mul_left_cancel₀ hz (show z*j = z*t by omega)

private def translate (i : Fin 5) : P where
  toFun t := t+i
  invFun t := t-i
  left_inv t := add_sub_cancel_right t i
  right_inv t := sub_add_cancel t i

private def triple : P where
  toFun t := 3*t
  invFun t := 2*t
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Multiply positions by three modulo five for x; y remains translation by one. -/
def fiveTriple : F →* P := FreeGroup.lift fun i => if i=0 then triple else translate 1

private theorem triple_depth (n : ℕ) :
    ∃ j : Fin 5, j ≠ 0 ∧ fiveTriple (depthWord n) = translate j := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := ih
    rw [depthWord,map_commutatorElement,map_inv,map_pow,h]
    exact (by decide +kernel : ∀ a : Fin 5, a ≠ 0 → ∃ b : Fin 5, b ≠ 0 ∧
      ⁅(fiveTriple liftX)⁻¹,(translate a)^3⁆ = translate b) j hj

private def tripleValue (a : Fin 5) : P :=
  let k := translate a
  let b := ⁅k^35, fiveTriple X⁆
  let g := k^(-14:ℤ)*(fiveTriple X*k*(fiveTriple X)⁻¹)^3
  b*(g*(fiveTriple e*k)*g⁻¹)*b⁻¹

private theorem triple_value {n : ℕ} {j : Fin 5} (h : fiveTriple (depthWord n) = translate j) :
    fiveTriple (corrected n) = tripleValue j := by
  have hidden_id : fiveTriple (Feedback.hidden n) = 1 := by
    simp only [Feedback.hidden,map_commutatorElement,map_mul,map_inv,h]
    exact (by decide +kernel : ∀ a : Fin 5,
      ⁅translate a, fiveTriple Y * translate a * (fiveTriple Y)⁻¹⁆ = 1) j
  have added_id : fiveTriple (addition n) = 1 := by
    simp only [addition,map_mul,map_inv,hidden_id]; group
  simp only [corrected,exitWord,near,bridge,mixed,map_commutatorElement,map_mul,map_inv,map_pow,
    map_zpow,h,killed_by_180 fiveTriple n perm_pow,added_id,inv_one,mul_one,one_mul,tripleValue]

theorem triple_miss (n : ℕ) : fiveTriple (corrected n) ≠ fiveTriple e := by
  obtain ⟨j,hj,h⟩ := triple_depth n
  rw [triple_value h]
  exact (by decide +kernel : ∀ a : Fin 5, a ≠ 0 → tripleValue a ≠ fiveTriple e) j hj

/-- The extra correction compiles solely to second-row conjugations; the
prefix used for the previous crossing remains intact. -/
def extra (n : ℕ) := Terminal.conjugateIds true (correction n).toWord

theorem extra_run (n : ℕ) : groupRun (extra n) (f,exitWord n) = (f,corrected n) := by
  unfold extra
  rw [RawCN.c_run _ (Terminal.ids_only true _)]
  simp [corrected,RawCN.conjOf,Terminal.ids_right,RestartExit.lastBlock,FreeGroup.mk_toWord]

private theorem transports {G : Type*} [Group G] (φ : F →* G) {pre : List Move} {v : F}
    (hp : evalState (wordRun pre Endpoints.start) = (f,v)) (hv : φ v = φ e) :
    project φ (evalState (wordRun (pre ++ backwardMoves) Endpoints.start)) =
      project φ (evalState inputPair) := by
  have same : project φ (evalState (wordRun pre Endpoints.start)) = project φ (evalState targetPair) := by
    rw [hp]; exact Prod.ext rfl hv
  rw [raw_append,project_wordRun,same,← project_wordRun,backward_exact]

/-- The same list, chosen before the tests, passes all the polygon tests and
the preceding tests at once, but fails the multiplication-by-three test. -/
theorem polygon_route (n : ℕ) :
    ∃ pre : List Move, evalState (wordRun pre Endpoints.start) = (f,exitWord n) ∧
      let path := (pre ++ extra n) ++ backwardMoves
      let last := evalState (wordRun path Endpoints.start)
      project (combined n) last = project (combined n) (evalState inputPair) ∧
      (∀ m : ℕ, project (polygon m) last = project (polygon m) (evalState inputPair)) ∧
      (∀ (G : Type) [Group G] [Finite G] (φ : F →* G), φ f = 1 →
        project φ last = project φ (evalState inputPair)) ∧
      project fiveTriple last ≠ project fiveTriple (evalState inputPair) := by
  obtain ⟨pre,hp,_⟩ := crossing_route n
  have here : evalState (wordRun (pre ++ extra n) Endpoints.start) = (f,corrected n) := by
    rw [raw_append,eval_wordRun,hp,extra_run]
  refine ⟨pre,hp,transports _ here (preserves_combined n),fun m => transports _ here (polygon_hit m n),
    fun G _ _ φ hf => transports _ here (preserves_finite φ hf n),?_⟩
  intro hit
  rw [raw_append,← backward_exact] at hit
  have same := image_suffix_injective _ fiveTriple backwardMoves _ _ hit
  rw [here] at same
  exact triple_miss n (congrArg Prod.snd same)

/-- The square is trivial in every polygon and in the earlier five-point probe.
In the new five-point action it acts as a reflection. -/
def square := (f*X)^2

def reverseAdjuster : ℕ → F
  | 0 => adjuster 0
  | n+1 => ⁅r,reverseAdjuster n⁆⁻¹

def secondCorrection (n : ℕ) := ⁅reverseAdjuster n,square⁆^3
def jointWord (n : ℕ) := secondCorrection n * corrected n * (secondCorrection n)⁻¹

private theorem reverse_layer (n : ℕ) : reverseAdjuster n ∈ layer n := by
  induction n with
  | zero => exact adjuster_layer 0
  | succ n ih =>
    apply (layer (n+1)).inv_mem
    rw [layer,Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.subset_normalClosure (Set.mem_singleton r)) ih

private theorem reverse_trivial {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1) (n : ℕ) :
    φ (reverseAdjuster n) = 1 := by
  induction n with
  | zero => exact adjuster_trivial φ hf 0
  | succ n ih => simp [reverseAdjuster,map_commutatorElement,ih]

private theorem square_polygon (m : ℕ) : polygon m square = 1 := by
  rw [← reduce_line]
  exact (congrArg (reduceIndex m) (show line square = 1 by decide +kernel)).trans (map_one _)

private theorem second_old (n : ℕ) : combined n (secondCorrection n) = 1 := by
  have depth : π n (reverseAdjuster n) = 1 := (QuotientGroup.eq_one_iff _).mpr (reverse_layer n)
  refine Prod.ext (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)) ?_
  · change π n (secondCorrection n) = 1
    simp [secondCorrection,map_commutatorElement,depth]
  · change seven (secondCorrection n) = 1
    simp [secondCorrection,map_commutatorElement,reverse_trivial seven (by decide +kernel)]
  · change five (secondCorrection n) = 1
    simp [secondCorrection,map_commutatorElement,reverse_trivial five (by decide +kernel)]
  · change ten (secondCorrection n) = 1
    simp [secondCorrection,map_commutatorElement,show ten square = 1 by decide +kernel]
  · change probe (secondCorrection n) = 1
    simp [secondCorrection,map_commutatorElement,show probe square = 1 by decide +kernel]

private theorem synchronized (n : ℕ) : ∃ a : Fin 5,
    fiveTriple (depthWord n) = translate a ∧ fiveTriple (reverseAdjuster n) = translate (4*a) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨a,hk,hr⟩ := ih
    rw [depthWord,reverseAdjuster,map_inv,map_commutatorElement,map_commutatorElement,map_inv,map_pow,hk,hr]
    exact (by decide +kernel : ∀ i : Fin 5, ∃ b : Fin 5,
      ⁅(fiveTriple liftX)⁻¹,(translate i)^3⁆ = translate b ∧
      ⁅fiveTriple r,translate (4*i)⁆⁻¹ = translate (4*b)) a

theorem joint_triple (n : ℕ) : fiveTriple (jointWord n) = fiveTriple e := by
  obtain ⟨a,hk,hr⟩ := synchronized n
  let knob (i : Fin 5) : P := ⁅translate (4*i),fiveTriple square⁆^3
  have eq : fiveTriple (jointWord n) = knob a * tripleValue a * (knob a)⁻¹ := by
    rw [jointWord,map_mul,map_mul,map_inv,triple_value hk]
    simp only [secondCorrection,map_pow,map_commutatorElement,hr,knob]
  rw [eq]
  exact (by decide +kernel : ∀ i : Fin 5, knob i * tripleValue i * (knob i)⁻¹ = fiveTriple e) a

/-- One list passes the multiplier-three test along with all polygon tests
and the full set of tests previously satisfied. -/
theorem joint_route (n : ℕ) :
    ∃ pre : List Move, evalState (wordRun pre Endpoints.start) = (f,jointWord n) ∧
      let last := evalState (wordRun (pre ++ backwardMoves) Endpoints.start)
      project (combined n) last = project (combined n) (evalState inputPair) ∧
      project fiveTriple last = project fiveTriple (evalState inputPair) ∧
      (∀ m : ℕ, project (polygon m) last = project (polygon m) (evalState inputPair)) ∧
      (∀ (G : Type) [Group G] [Finite G] (φ : F →* G), φ f = 1 →
        project φ last = project φ (evalState inputPair)) := by
  obtain ⟨p,hp,_⟩ := crossing_route n
  let tailMoves := Terminal.conjugateIds true (secondCorrection n).toWord
  let pre := (p ++ extra n) ++ tailMoves
  have here : evalState (wordRun pre Endpoints.start) = (f,jointWord n) := by
    dsimp [pre]; rw [raw_append,eval_wordRun,raw_append,eval_wordRun,hp,extra_run]
    unfold tailMoves
    rw [RawCN.c_run _ (Terminal.ids_only true _)]
    simp [jointWord,RawCN.conjOf,Terminal.ids_right,RestartExit.lastBlock,FreeGroup.mk_toWord]
  refine ⟨pre,here,transports _ here ?_,transports _ here (joint_triple n),
    fun m => transports _ here ?_,fun G _ _ φ hf => transports _ here ?_⟩
  · simp only [jointWord,map_mul,map_inv,second_old,inv_one,one_mul,mul_one,preserves_combined]
  · simp [jointWord,secondCorrection,map_commutatorElement,square_polygon,polygon_hit]
  · simp [jointWord,secondCorrection,map_commutatorElement,reverse_trivial φ hf,preserves_finite φ hf]

/-- Here x swaps two disjoint pairs and y cycles through all five points.
This action detects the entire family of outer conjugators at once. -/
def periodTest : F →* P := FreeGroup.lift fun i => if i=0 then
  Equiv.swap 1 2 * Equiv.swap 3 4 else
  Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 * Equiv.swap 2 4

private def seed : P := Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1 * Equiv.swap 1 4

private theorem period_depth (n : ℕ) :
    periodTest (depthWord n) = seed ∨ periodTest (depthWord n) = seed⁻¹ := by
  induction n with
  | zero => left; decide +kernel
  | succ n ih =>
    rw [depthWord,map_commutatorElement,map_inv,map_pow]
    rcases ih with h|h <;> rw [h]
    · right; decide +kernel
    · left; decide +kernel

private def outgoing (k : P) : P :=
  let t := periodTest X
  let y := periodTest Y
  let g := k^(-14:ℤ)*(t*k*t⁻¹)^3
  let w := y⁻¹*t⁻¹
  let h := ⁅k,y*k*y⁻¹⁆
  g*(periodTest e*k)*g⁻¹ * (w*periodTest f*w⁻¹*((w*h)*(periodTest f)⁻¹*(w*h)⁻¹))

theorem period_orders (n : ℕ) (a : F) :
    orderOf (periodTest (a*(near n * addition n)*a⁻¹)) = 5 ∧ orderOf (periodTest e) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have base : periodTest (near n * addition n) = outgoing (periodTest (depthWord n)) := by
    simp only [near,mixed,addition,Feedback.hidden,outgoing,map_mul,map_inv,map_pow,map_zpow,
      map_commutatorElement]
  have relation : SemiconjBy (periodTest a) (periodTest (near n * addition n))
      (periodTest (a*(near n * addition n)*a⁻¹)) := by
    change _ * _ = periodTest (a*(near n*addition n)*a⁻¹) * periodTest a
    simp only [map_mul,map_inv]; group
  rw [← relation.orderOf_eq _,base]
  constructor
  · rcases period_depth n with h|h <;> rw [h] <;> apply orderOf_eq_prime <;> decide +kernel
  · apply orderOf_eq_prime <;> decide +kernel

theorem joint_conjugator (n : ℕ) :
    ∃ a : F, jointWord n = a*(near n*addition n)*a⁻¹ := by
  refine ⟨secondCorrection n*correction n*bridge n,?_⟩
  unfold jointWord corrected exitWord
  group

/-- After the two new corrections, even a tail allowed to use all fourteen moves
requires at least two more writes into row two to reach the short exit. -/
theorem joint_tail_needs_two (n : ℕ) (ms : List Move)
    (hit : groupRun ms (f,jointWord n) = (f,e)) : 2 ≤ Endpoint.bCount ms := by
  obtain ⟨a,ha⟩ := joint_conjugator n
  apply two_second_writes periodTest 5 ms (f,jointWord n)
  · exact Or.inr Endpoint.ey_f
  · change (Endpoint.yExp (jointWord n)).toAdd = 0
    have hy : Endpoint.yExp (jointWord n) = 1 := by
      rw [ha,map_mul,map_mul,map_inv,repaired_exit_y]; simp
    rw [hy]; rfl
  · change (periodTest (jointWord n))^5 = 1
    rw [ha]
    simpa only [(period_orders n a).1] using
      pow_orderOf_eq_one (periodTest (a*(near n*addition n)*a⁻¹))
  · rw [hit]; change (Endpoint.yExp e).toAdd = 0; rw [e_form]; decide +kernel
  · rw [hit]; change (periodTest e)^5 ≠ 1; decide +kernel

theorem joint_free_miss (n : ℕ) (pre : List Move)
    (hp : evalState (wordRun pre Endpoints.start) = (f,jointWord n)) :
    wordRun (pre ++ backwardMoves) Endpoints.start ≠ inputPair := by
  intro hit
  have projected := congrArg (fun s => project periodTest (evalState s)) hit
  rw [raw_append,← backward_exact] at projected
  have same := image_suffix_injective _ periodTest backwardMoves _ _ projected
  rw [hp] at same
  have eq : periodTest (jointWord n) = periodTest e := congrArg Prod.snd same
  obtain ⟨a,ha⟩ := joint_conjugator n
  rw [ha] at eq
  obtain ⟨p,q⟩ := period_orders n a
  rw [eq,q] at p
  contradiction

/-- Coordinates of the depth error used to compare subsequent branches. -/
theorem depth_period_choices (n : ℕ) : periodTest (depthWord n) = periodTest liftY ∨
    periodTest (depthWord n) = (periodTest liftY)⁻¹ := by
  rw [show periodTest liftY = seed by decide +kernel]; exact period_depth n

theorem polygon_depth_commutes (m n : ℕ) : Commute (polygon m (depthWord n)) (polygon m f) := by
  have h : Commute (line (depthWord n)) (line f) := by
    rw [line_depth,show line f = .r (-7) by decide +kernel]
    change DihedralGroup.r _ = DihedralGroup.r _
    exact congrArg DihedralGroup.r (add_comm _ _)
  rw [← reduce_line]; exact h.map (reduceIndex m)

theorem triple_depth_commutes (n : ℕ) : Commute (fiveTriple (depthWord n)) (fiveTriple f) := by
  obtain ⟨i,_,h⟩ := triple_depth n
  rw [h]; exact (by decide +kernel : ∀ j, translate j * fiveTriple f = fiveTriple f * translate j) i

open Lean in
run_cmd do
  for name in [``line_hit, ``polygon_hit, ``preserves_combined, ``preserves_finite,
      ``unique_power, ``triple_miss, ``extra_run, ``polygon_route, ``joint_triple, ``joint_route,
      ``period_orders, ``joint_tail_needs_two, ``joint_free_miss] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"

end AK3.Lift.Polygon
