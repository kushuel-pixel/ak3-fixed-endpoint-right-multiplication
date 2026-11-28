import AK3LiftPolygon
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Branch before the first obstructed multiplication. Keep the period-test
second row an involution at every atomic step up to the short exit. -/
namespace AK3.Lift.EarlyTurn
open Verify.AtomicSemantics AK3.SSeven AK3.Lift.DeepReturn AK3.Lift.Feedback AK3.Lift.Crossing AK3.Lift.Polygon
open scoped commutatorElement
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

private abbrev ρ := periodTest
private def C {G : Type*} [Group G] (a b : G) := a*b*a⁻¹
private theorem map_C {G : Type*} [Group G] (φ : F →* G) (a b : F) :
    φ (C a b) = C (φ a) (φ b) := by simp only [C,map_mul,map_inv]
private theorem order_C (a b : P) : orderOf (C a b) = orderOf b := by
  have h : SemiconjBy a b (C a b) := by change a*b = a*b*a⁻¹*a; group
  exact (h.orderOf_eq a).symm

/-- Six old and one alternative first steps, with the same first row. -/
def opening : List Move := [.m12,.m12,.m12,.m12,.m12,.m11]
theorem first_fork :
    ρ (groupRun opening (f,r)).2 = ρ r ∧
    orderOf (ρ (groupRun (opening ++ [.m5]) (f,r)).2) = 5 ∧
    project ρ (groupRun (opening ++ [.m13]) (f,r)) = project ρ (f,e) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by decide +kernel, orderOf_eq_prime (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private def oriented (n : ℕ) := if ρ (depthWord n) = ρ liftY then depthWord n else (depthWord n)⁻¹
def key (n : ℕ) := ⁅oriented n,f^3⁆
private theorem oriented_image (n : ℕ) : ρ (oriented n) = ρ liftY := by
  unfold oriented
  split <;> rename_i h
  · exact h
  · rw [map_inv,(depth_period_choices n).resolve_left h,inv_inv]

private def xCopy (n : ℕ) := (C Y⁻¹ (key n))^2 * C Y (key n)
private def yCopy (n : ℕ) := ((key n)⁻¹ * (C Y (key n))⁻¹)^2
private def copy (n : ℕ) : F →* F := FreeGroup.lift fun i => if i=0 then xCopy n else yCopy n

private theorem copy_seen (n : ℕ) (g : F) : ρ (copy n g) = ρ g := by
  have hk : ρ (key n) = ⁅ρ liftY,(ρ f)^3⁆ := by rw [key,map_commutatorElement,map_pow,oriented_image]
  have comp : ρ.comp (copy n) = ρ := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · simp only [MonoidHom.comp_apply,copy,FreeGroup.lift_apply_of]
      change ρ (xCopy n) = ρ X
      simp only [xCopy,map_mul,map_pow,map_C,map_inv,hk]; decide +kernel
    · simp only [MonoidHom.comp_apply,copy,FreeGroup.lift_apply_of]
      change ρ (yCopy n) = ρ Y
      simp only [yCopy,map_mul,map_pow,map_C,map_inv,hk]; decide +kernel
  exact DFunLike.congr_fun comp g

private theorem copy_erased {G : Type*} [Group G] (φ : F →* G) (n : ℕ) (h : φ (key n) = 1) (g : F) :
    φ (copy n g) = 1 := by
  have comp : φ.comp (copy n) = 1 := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · simp only [MonoidHom.comp_apply,copy,FreeGroup.lift_apply_of]
      change φ (xCopy n) = 1; simp [xCopy,C,h]
    · simp only [MonoidHom.comp_apply,copy,FreeGroup.lift_apply_of]
      change φ (yCopy n) = 1; simp [yCopy,C,h]
  exact DFunLike.congr_fun comp g

private theorem kills_of_commute {G : Type*} [Group G] (φ : F →* G) (n : ℕ)
    (h : Commute (φ (depthWord n)) (φ f)) : φ (key n) = 1 := by
  rw [key,map_commutatorElement,map_pow,commutatorElement_eq_one_iff_mul_comm]
  unfold oriented; split
  · exact (h.pow_right 3).eq
  · rw [map_inv]; exact (h.inv_left.pow_right 3).eq

theorem killed_combined (n : ℕ) : combined n (key n) = 1 := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)) ?_
  · change π n (key n) = 1
    apply kills_of_commute
    rw [show π n (depthWord n) = 1 from (QuotientGroup.eq_one_iff _).mpr (depthWord_mem n)]
    exact Commute.one_left _
  · change seven (key n) = 1
    rw [key,map_commutatorElement,map_pow,show seven f = 1 by decide +kernel,one_pow]; simp
  · change five (key n) = 1
    rw [key,map_commutatorElement,map_pow,show five f = 1 by decide +kernel,one_pow]; simp
  · change polygon 5 (key n) = 1
    exact kills_of_commute _ _ (polygon_depth_commutes _ _)
  · change probe (key n) = 1
    rw [key,map_commutatorElement,map_pow,show (probe f)^3 = 1 by decide +kernel]; simp

/-- Observational equality for every action killing the one steering word. -/
private def Same (n : ℕ) (u v : F) := ∀ (G : Type) [Group G] (φ : F →* G), φ (key n) = 1 → φ u = φ v

private def signed (a : F) (pos : Bool) := if pos then a else a⁻¹
private def Plan (s : F) : F → Prop :=
  Relation.ReflTransGen (fun u v => (∃ g, v = C g u) ∨ (∃ pos, v = u*signed f pos)) s

private theorem plan_turn {s t : F} (p : Plan s t) (g : F) : Plan s (C g t) :=
  p.tail (.inl ⟨g,rfl⟩)

private theorem plan_append {s t : F} (p : Plan s t) {v : F} (hv : v ∈ fNormal) : Plan s (t*v) := by
  have write {a : F} (pa : Plan s a) {b : F} (hb : b ∈ Group.conjugatesOfSet ({f} : Set F)) (pos : Bool) :
      Plan s (a * signed b pos) := by
    obtain ⟨u,hu,h⟩ := Group.mem_conjugatesOfSet_iff.mp hb
    obtain rfl : u = f := Set.mem_singleton_iff.mp hu
    obtain ⟨g,rfl⟩ := isConj_iff.mp h
    have h₁ := plan_turn pa g⁻¹
    have h₂ : Plan s (C g⁻¹ a * signed f pos) := h₁.tail (.inr ⟨pos,rfl⟩)
    have h₃ := plan_turn h₂ g
    cases pos <;> simpa [C,signed,mul_assoc] using h₃
  change v ∈ Subgroup.closure (Group.conjugatesOfSet ({f} : Set F)) at hv
  induction hv using Subgroup.closure_induction_right with
  | one => simpa using p
  | mul_right x _ y hy ih => simpa [signed,mul_assoc] using write ih hy true
  | mul_inv_cancel x _ y hy ih => simpa [signed,mul_assoc] using write ih hy false

private theorem old_plan (n : ℕ) : Plan r (jointWord n) := by
  have hw : r⁻¹*e*depthWord n ∈ fNormal := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((r⁻¹*e)*depthWord n) = 1
    rw [map_mul,increment_image,depthWord_image,inv_mul_cancel]
  have p : Plan r (e*depthWord n) := by
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using plan_append (s := r) (.refl : Plan r r) hw
  have hf : f ∈ fNormal := Subgroup.subset_normalClosure (Set.mem_singleton _)
  have ha : addition n ∈ fNormal := fNormal.mul_mem
    (Subgroup.Normal.conj_mem inferInstance _ hf _) (Subgroup.Normal.conj_mem inferInstance _ (fNormal.inv_mem hf) _)
  obtain ⟨g,hg⟩ := joint_conjugator n
  rw [hg]; exact plan_turn (plan_append (plan_turn p (mixed n)) ha) g

private def Valid (s : GroupState) := s.1 = f ∧ orderOf (ρ s.2) = 2
private def Safe (s t : F) := ∃ ms : List Move, groupRun ms (f,s) = (f,t) ∧
  ∀ i, Valid (groupRun (ms.take i) (f,s))

private theorem safe_trans {u v w : F} (h : Safe u v) (k : Safe v w) : Safe u w := by
  obtain ⟨a,ha,sa⟩ := h; obtain ⟨b,hb,sb⟩ := k
  refine ⟨a++b,by rw [Class31Route.groupRun_append,ha,hb],?_⟩
  intro i; rw [List.take_append]
  by_cases hi : i ≤ a.length
  · simpa [Nat.sub_eq_zero_of_le hi] using sa i
  · rw [List.take_of_length_le (by omega),Class31Route.groupRun_append,ha]
    exact sb _

private theorem safe_turn (s g : F) (hs : orderOf (ρ s) = 2) : Safe s (C g s) := by
  let ms := Terminal.conjugateIds true g.toWord
  refine ⟨ms,?_,?_⟩
  · unfold ms; rw [RawCN.c_run _ (Terminal.ids_only true _)]
    simp [C,RawCN.conjOf,Terminal.ids_right,RestartExit.lastBlock,FreeGroup.mk_toWord]
  · have each : ∀ w m, m ∈ Terminal.conjugateIds true w → 10 ≤ moveId m := by
      intro w; induction w with
      | nil => simp [Terminal.conjugateIds]
      | cons l w ih =>
        intro m hm; rw [Terminal.conjugateIds,List.mem_append,List.mem_singleton] at hm
        rcases hm with h|rfl
        · exact ih _ h
        · rcases l with ⟨i,b⟩; fin_cases i <;> cases b <;> decide
    have keep (l : List Move) (z : GroupState) (hl : ∀ m ∈ l, 10 ≤ moveId m)
        (hv : Valid z) : Valid (groupRun l z) := by
      induction l generalizing z with
      | nil => exact hv
      | cons m l ih =>
        apply ih _ (fun a h => hl a (List.mem_cons_of_mem _ h))
        obtain ⟨a,b⟩ := z; obtain ⟨ha,hb⟩ := hv
        have hm := hl m (List.mem_cons_self ..)
        have tc (c : F) : orderOf (ρ (C c b)) = 2 := by rw [map_C,order_C,hb]
        cases m <;> first | exact ⟨ha,tc _⟩ | contradiction
    intro i; apply keep _ _ (fun m hm => each _ m (List.mem_of_mem_take hm)) ⟨rfl,hs⟩

private theorem safe_write (s : F) (pos : Bool) (hs : orderOf (ρ s) = 2)
    (ht : orderOf (ρ (s*signed f pos)) = 2) : Safe s (s*signed f pos) := by
  cases pos
  · refine ⟨[.m5],rfl,?_⟩; rintro (_|i)
    · exact ⟨rfl,hs⟩
    · rw [List.take_of_length_le (by simp)]; exact ⟨rfl,ht⟩
  · refine ⟨[.m4],rfl,?_⟩; rintro (_|i)
    · exact ⟨rfl,hs⟩
    · rw [List.take_of_length_le (by simp)]; exact ⟨rfl,ht⟩

private theorem goal_order : orderOf (ρ e) = 2 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
private theorem order_from_image {u : F} (hu : ρ u = ρ e) : orderOf (ρ u) = 2 :=
  (congrArg orderOf hu).trans goal_order
private abbrev post := Y*X⁻¹*Y⁻¹

/-- Simulate a write with precisely one write of the same sign. The two
conjugations are invisible wherever the key vanishes. -/
private theorem steer_write (n : ℕ) (u : F) (pos : Bool) (hu : ρ u = ρ e) :
    ∃ v, Safe u v ∧ ρ v = ρ e ∧ Same n v (u*signed f pos) := by
  let a := copy n X
  let b := copy n post
  let first := C a u
  let middle := first*signed f pos
  have ha : ρ first = C (ρ X) (ρ e) := by rw [map_C,hu]; exact congrArg (C · (ρ e)) (copy_seen n X)
  have hm : ρ middle = C (ρ X) (ρ e) * ρ f := by
    cases pos
    · change ρ (first*f⁻¹) = _; rw [map_mul,map_inv,ha,show (ρ f)⁻¹ = ρ f by decide +kernel]
    · change ρ (first*f) = _; rw [map_mul,ha]
  have hm2 : orderOf (ρ middle) = 2 := by rw [hm]; apply orderOf_eq_prime <;> decide +kernel
  refine ⟨C b middle, safe_trans (safe_turn u a (order_from_image hu))
    (safe_trans (safe_write first pos (by rw [ha,order_C,goal_order]) hm2) (safe_turn middle b hm2)),?_,?_⟩
  · rw [map_C,show ρ b = ρ post from copy_seen _ _,hm]; decide +kernel
  · intro G _ φ hk
    change φ (C (copy n post) (C (copy n X) u * signed f pos)) = _
    have erase (z w : F) : φ (C (copy n z) w) = φ w := by
      rw [map_C,copy_erased φ n hk]; simp [C]
    rw [erase,map_mul,erase,map_mul φ u]

private theorem simulate (n : ℕ) {s t : F} (p : Plan s t) (hs : ρ s = ρ e) :
    ∃ u, Safe s u ∧ ρ u = ρ e ∧ Same n u t := by
  induction p with
  | refl =>
    exact ⟨s,⟨[],rfl,fun i => by simp only [List.take_nil,groupRun]; exact ⟨rfl,order_from_image hs⟩⟩,
      hs,fun _ _ _ _ => rfl⟩
  | tail _ step ih =>
    obtain ⟨u,path,hu,old⟩ := ih
    rcases step with ⟨g,rfl⟩ | ⟨pos,rfl⟩
    · let a := g*(copy n g)⁻¹
      refine ⟨C a u,safe_trans path (safe_turn _ _ (order_from_image hu)),?_,?_⟩
      · simp [a,C,copy_seen,hu]
      · intro G _ φ hk
        simp only [a,map_C,map_mul,map_inv,copy_erased φ n hk,inv_one,mul_one,old G φ hk]
    · obtain ⟨v,more,hv,keep⟩ := steer_write n u pos hu
      exact ⟨v,safe_trans path more,hv,fun G _ φ hk =>
        (keep G φ hk).trans (by rw [map_mul,map_mul,old G φ hk])⟩

def fork := opening ++ [.m13]
private abbrev frame := Y⁻¹*X⁻¹*Y^5
private def forkState := C frame r

private theorem fork_run : groupRun fork (f,r) = (f,forkState) := by decide +kernel
private theorem fork_seen : ρ forkState = ρ e := by decide +kernel

private theorem fork_valid (i : ℕ) : Valid (groupRun (fork.take i) (f,r)) := by
  have check : ∀ j : Fin 8, let s := groupRun (fork.take j.val) (f,r)
                            s.1 = f ∧ (ρ s.2)^2 = 1 ∧ ρ s.2 ≠ 1 := by decide +kernel
  by_cases hi : i < 8
  · obtain ⟨a,b,c⟩ := check ⟨i,hi⟩; exact ⟨a,orderOf_eq_prime b c⟩
  · rw [List.take_of_length_le (show fork.length ≤ i by change 7 ≤ i; omega),fork_run]
    exact ⟨rfl,order_from_image fork_seen⟩

/-- The witness chooses its list before any test. The period stays two even
inside each conjugation block and each signed multiplication. -/
theorem early_exit (n : ℕ) :
    ∃ tail : List Move, let ms := fork ++ tail
      (∀ i, let p := groupRun (ms.take i) (f,r)
            p.1 = f ∧ orderOf (periodTest p.2) = 2) ∧
      let u := (groupRun ms (f,r)).2
      periodTest u = periodTest e ∧
      ∀ (G : Type) [Group G] (φ : F →* G), φ (key n) = 1 → φ u = φ (jointWord n) := by
  have back : Plan forkState r := by
    have h := plan_turn (s := forkState) (.refl : Plan forkState forkState) frame⁻¹
    simpa [forkState,C,mul_assoc] using h
  obtain ⟨u,⟨tail,ht,safe⟩,seen,old⟩ := simulate n (back.trans (old_plan n)) fork_seen
  refine ⟨tail,?_,?_⟩
  · intro i
    change Valid (groupRun ((fork ++ tail).take i) (f,r))
    rw [List.take_append]
    by_cases hi : i ≤ fork.length
    · simpa [Nat.sub_eq_zero_of_le hi] using fork_valid i
    · rw [List.take_of_length_le (by omega),Class31Route.groupRun_append,fork_run]
      exact safe _
  · change ρ (groupRun (fork ++ tail) (f,r)).2 = ρ e ∧ _
    rw [Class31Route.groupRun_append,fork_run,ht]; exact ⟨seen,old⟩

/-- This action kills the steering key (f has order three), and separates the
actual second row from the goal even after steering. -/
def other : F →* P := FreeGroup.lift fun i => if i=0 then Equiv.swap 2 3 * Equiv.swap 3 4 else
  Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3 * Equiv.swap 3 4

theorem other_start_orders : orderOf (other r) = 3 ∧ orderOf (other e) = 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor <;> apply orderOf_eq_prime <;> decide +kernel

private def a : P := Equiv.swap 0 2 * Equiv.swap 3 4
private def b : P := Equiv.swap 0 3 * Equiv.swap 2 4
private def c : P := Equiv.swap 0 4 * Equiv.swap 2 3
private theorem other_depth (n : ℕ) : other (depthWord n) = a ∨ other (depthWord n) = b ∨ other (depthWord n) = c := by
  induction n with
  | zero => left; decide +kernel
  | succ n ih =>
    rw [depthWord,map_commutatorElement,map_inv,map_pow]
    rcases ih with h|h|h <;> rw [h]
    · right; left; decide +kernel
    · right; right; decide +kernel
    · left; decide +kernel

theorem other_difference (n : ℕ) : (other (jointWord n))^6 = 1 ∧ (other e)^6 ≠ 1 := by
  obtain ⟨g,hg⟩ := joint_conjugator n
  let value (k : P) :=
    let x := other X
    let y := other Y
    let h := ⁅k,C y k⁆
    let w := y⁻¹*x⁻¹
    let m := k^(-14:ℤ)*(C x k)^3
    C m (other e*k) * (C w (other f) * C (w*h) (other f)⁻¹)
  have mul_image : other (near n * addition n) = value (other (depthWord n)) := by
    simp only [near,addition,Feedback.hidden,mixed,value,C,map_commutatorElement,map_mul,map_inv,map_pow,map_zpow]
  have hv : (other (near n * addition n))^6 = 1 := by
    rw [mul_image]; rcases other_depth n with h|h|h <;> rw [h] <;> decide +kernel
  constructor
  · rw [hg,map_mul,map_mul,map_inv,conj_pow,hv]; simp
  · decide +kernel

private theorem other_key (n : ℕ) : other (key n) = 1 := by
  rw [key,map_commutatorElement,map_pow,show (other f)^3 = 1 by decide +kernel]; simp

private theorem residual_writes (n : ℕ) (u : F) (same : Same n u (jointWord n)) (ms : List Move)
    (hit : groupRun ms (f,u) = (f,e)) : 2 ≤ Endpoint.bCount ms := by
  have hyKey : Endpoint.yExp (key n) = 1 := by
    rw [key,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]; exact mul_comm _ _
  have hy : Endpoint.yExp u = 1 := by
    rw [same _ _ hyKey]
    obtain ⟨g,hg⟩ := joint_conjugator n
    rw [hg,map_mul,map_mul,map_inv,repaired_exit_y]; simp
  apply two_second_writes other 6 ms (f,u)
  · exact Or.inr Endpoint.ey_f
  · change (Endpoint.yExp u).toAdd = 0; rw [hy]; rfl
  · change (other u)^6 = 1; rw [same _ other (other_key n)]; exact (other_difference n).1
  · rw [hit]; change (Endpoint.yExp e).toAdd = 0; rw [e_form]; decide +kernel
  · rw [hit]; exact (other_difference n).2

/-- Every prefix up to the short exit keeps the first word fixed and the second
word of period two. Every continuation then agrees with the reference in the
period test. All the earlier endpoint comparisons still hold for this same list. -/
theorem early_route (n : ℕ) :
    ∃ tail : List Move, let pre := fork ++ tail
      let last := evalState (wordRun (pre ++ backwardMoves) Endpoints.start)
      (∀ i, let p := groupRun (pre.take i) (f,r)
            p.1 = f ∧ orderOf (periodTest p.2) = 2) ∧
      (∀ rest, project periodTest (evalState (wordRun (pre ++ rest) Endpoints.start)) =
        project periodTest (evalState (wordRun rest targetPair))) ∧
      project (combined n) last = project (combined n) (evalState inputPair) ∧
      project fiveTriple last = project fiveTriple (evalState inputPair) ∧
      (∀ m, project (polygon m) last = project (polygon m) (evalState inputPair)) ∧
      (∀ (G : Type) [Group G] [Finite G] (φ : F →* G), φ f = 1 →
        project φ last = project φ (evalState inputPair)) ∧
      project other last ≠ project other (evalState inputPair) ∧
      (∀ ms, groupRun ms (groupRun pre (f,r)) = (f,e) → 2 ≤ Endpoint.bCount ms) := by
  obtain ⟨tail,allSteps,period,same⟩ := early_exit n
  let pre := fork ++ tail
  let u := (groupRun pre (f,r)).2
  have hf : (groupRun pre (f,r)).1 = f := by
    simpa only [pre,List.take_length] using (allSteps (fork++tail).length).1
  have here : evalState (wordRun pre Endpoints.start) = (f,u) := by
    rw [eval_wordRun]; exact Prod.ext hf rfl
  obtain ⟨old,hold,hcomb,htriple,hpoly,hfinite⟩ := joint_route n
  have inherit {G : Type} [Group G] (φ : F →* G) (hk : φ (key n) = 1)
      (hit : project φ (evalState (wordRun (old ++ backwardMoves) Endpoints.start)) = project φ (evalState inputPair)) :
      project φ (evalState (wordRun (pre ++ backwardMoves) Endpoints.start)) = project φ (evalState inputPair) := by
    have eq : project φ (evalState (wordRun pre Endpoints.start)) = project φ (evalState (wordRun old Endpoints.start)) := by
      rw [here,hold]; exact Prod.ext rfl (same G φ hk)
    rw [← hit,raw_append pre backwardMoves,raw_append old backwardMoves,
      project_wordRun φ backwardMoves (wordRun pre Endpoints.start),eq,← project_wordRun]
  refine ⟨tail,allSteps,?_,inherit _ (killed_combined n) hcomb,
    inherit _ (kills_of_commute _ _ (triple_depth_commutes n)) htriple,
    fun m => inherit _ (kills_of_commute _ _ (polygon_depth_commutes m n)) (hpoly m),?_,?_,?_⟩
  · intro rest
    have eq : project ρ (evalState (wordRun pre Endpoints.start)) = project ρ (evalState targetPair) := by
      rw [here]; exact Prod.ext rfl period
    change project ρ (evalState (wordRun (pre++rest) Endpoints.start)) = _
    rw [raw_append,project_wordRun,eq,← project_wordRun]
  · intro G _ _ φ hk
    apply inherit _ _ (hfinite G φ hk)
    rw [key,map_commutatorElement,map_pow,hk,one_pow]; simp
  · intro hit
    change project other (evalState (wordRun (pre++backwardMoves) Endpoints.start)) = _ at hit
    rw [raw_append,← backward_exact] at hit
    have undo := image_suffix_injective _ other backwardMoves _ _ hit
    rw [here] at undo
    have equal : other (jointWord n) = other e := (same _ other (other_key n)).symm.trans (congrArg Prod.snd undo)
    exact (other_difference n).2 (equal ▸ (other_difference n).1)

  · intro ms hit
    apply residual_writes n u same ms
    have pair : groupRun pre (f,r) = (f,u) := Prod.ext hf rfl
    change groupRun ms (groupRun pre (f,r)) = (f,e) at hit
    rw [pair] at hit; exact hit

open Lean in
run_cmd do
  for name in [``first_fork, ``killed_combined, ``early_exit, ``other_start_orders, ``other_difference, ``early_route] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"

end AK3.Lift.EarlyTurn
