import AK3LiftRecolor

/-! Review lemma against research/normal-return-lift at a139490.
A run leaving the signed conjugacy class of its initial second row must
use a nontrivial first row in the quotient at a second-row multiplication. -/
namespace AK3.Lift.NormalClosureReview

open Verify.AtomicSemantics AK3.Lift.DeepReturn AK3.Lift.RowBlocks
open AK3.Lift.MiddleWord AK3.SSeven.Endpoint

private theorem second_step {u : F} (m : Move) (s : GroupState)
    (h : m = .m4 ∨ m = .m5 → s.1 ∈ rowNormal u) :
    Block u s.2 (groupStep m s).2 := by
  obtain ⟨a,b⟩ := s
  have atom (op : RowMove) : Block u b (rowStep u b op) := .single ⟨op,rfl⟩
  cases m
  case m1 => exact atom .invert
  case m4 =>
    have ha : rowProjection u a = 1 := (QuotientGroup.eq_one_iff _).mpr (h (Or.inl rfl))
    apply (block_iff_matches ..).mpr
    refine ⟨false, ?_⟩
    change IsConj (rowProjection u b) (rowProjection u (b*a))
    rw [map_mul, ha, mul_one]
  case m5 =>
    have ha : rowProjection u a = 1 := (QuotientGroup.eq_one_iff _).mpr (h (Or.inr rfl))
    apply (block_iff_matches ..).mpr
    refine ⟨false, ?_⟩
    change IsConj (rowProjection u b) (rowProjection u (b*a⁻¹))
    rw [map_mul, map_inv, ha, inv_one, mul_one]
  case m10 => exact atom (.conj Verify.ReducedWords.xLetter)
  case m11 => exact atom (.conj Verify.ReducedWords.XLetter)
  case m12 => exact atom (.conj Verify.ReducedWords.yLetter)
  case m13 => exact atom (.conj Verify.ReducedWords.YLetter)
  all_goals exact .refl

/-- The first loss of the starting signed conjugacy class occurs at an
official second-row multiplication, with a first row outside the normal closure. -/
theorem first_loss {u : F} (ms : List Move) (s : GroupState)
    (obstructed : ¬ Block u s.2 (groupRun ms s).2) :
    ∃ l m tail, ms = l ++ m :: tail ∧ (m = .m4 ∨ m = .m5) ∧
      (groupRun l s).1 ∉ rowNormal u ∧
      (∀ i, Block u s.2 (groupRun (l.take i) s).2) ∧
      ¬ Block u s.2 (groupStep m (groupRun l s)).2 := by
  classical
  obtain ⟨l,m,tail,eq,earlier,after⟩ := FirstExcursion.first_gain
    (fun t => ¬ Block u s.2 t.2) ms s (fun no => no .refl) obstructed
  have before (i : ℕ) : Block u s.2 (groupRun (l.take i) s).2 := not_not.mp (earlier i)
  have atCut : Block u s.2 (groupRun l s).2 := by simpa using before l.length
  have necessary : ¬ ((m = .m4 ∨ m = .m5) → (groupRun l s).1 ∈ rowNormal u) :=
    fun h => after (atCut.trans (second_step m _ h))
  push Not at necessary
  exact ⟨l,m,tail,eq,necessary.1,necessary.2,before,after⟩

/-- Uniform in the integer k, with arbitrary intermediate states and an
arbitrary final first row. Only the final second row is prescribed. -/
theorem power_exit_must_use_outside {k : ℤ} (hk : |k| < 367567200)
    (ms : List Move) (hit : (groupRun ms (powerCandidate k,r)).2 = e) :
    ∃ l m tail, ms = l ++ m :: tail ∧ (m = .m4 ∨ m = .m5) ∧
      (groupRun l (powerCandidate k,r)).1 ∉ rowNormal (powerCandidate k) := by
  have obs : ¬ Block (powerCandidate k) r (groupRun ms (powerCandidate k,r)).2 := by
    rw [hit]
    exact Recolor.interval_excluded (abs_lt.mp hk).1 (abs_lt.mp hk).2
  obtain ⟨l,m,tail,eq,second,outside,_,_⟩ := first_loss ms (powerCandidate k,r) obs
  exact ⟨l,m,tail,eq,second,outside⟩

/-- Without a first-row multiplication the first row can only be inverted,
conjugated or left unchanged, all of which preserve triviality in a quotient. -/
private theorem no_first_write {G : Type*} [Group G] (φ : F →* G)
    (ms : List Move) (s : GroupState) (hz : aCount ms = 0) :
    φ (groupRun ms s).1 = 1 ↔ φ s.1 = 1 := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨a,b⟩ := s
    obtain ⟨hm,ht⟩ := Nat.add_eq_zero_iff.mp hz
    rw [groupRun,ih _ ht]
    cases m <;> simp_all [aInc,groupStep,Verify.X,Verify.Y,mul_eq_one_iff_eq_inv]

/-- When the first row returns to the normal closure, first-row multiplications
must occur both before and after that use of an outside word. -/
theorem power_exit_ordered {k : ℤ} (hk : |k| < 367567200) (ms : List Move)
    (hit : (groupRun ms (powerCandidate k,r)).2 = e)
    (back : (groupRun ms (powerCandidate k,r)).1 ∈ rowNormal (powerCandidate k)) :
    ∃ l m tail, ms = l ++ m :: tail ∧ (m = .m4 ∨ m = .m5) ∧
      (groupRun l (powerCandidate k,r)).1 ∉ rowNormal (powerCandidate k) ∧
      0 < aCount l ∧ 0 < aCount tail := by
  obtain ⟨l,m,tail,eq,write,outside⟩ := power_exit_must_use_outside hk ms hit
  let π := rowProjection (powerCandidate k)
  have start : π (powerCandidate k) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have nontrivial : π (groupRun l (powerCandidate k,r)).1 ≠ 1 :=
    fun h => outside ((QuotientGroup.eq_one_iff _).mp h)
  have after : π (groupStep m (groupRun l (powerCandidate k,r))).1 ≠ 1 := by
    rcases write with h|h <;> subst m <;> exact nontrivial
  have finish : π (groupRun ms (powerCandidate k,r)).1 = 1 :=
    (QuotientGroup.eq_one_iff _).mpr back
  rw [eq,Class31Route.groupRun_append,groupRun] at finish
  refine ⟨l,m,tail,eq,write,outside,?_,?_⟩
  · by_contra! hz
    exact nontrivial ((no_first_write π l _ (by omega)).mpr start)
  · by_contra! hz
    exact after ((no_first_write π tail _ (by omega)).mp finish)

/-- At k = 0 the required use by itself is easy to realize: after m2 the
first row is outside, and m4 uses it. The resulting second word differs from e. -/
theorem two_move_example :
    (groupRun [.m2] (f,r)).1 ∉ rowNormal f ∧
    (groupRun [.m2,.m4] (f,r)).2 ≠ e := by
  let φ : F →* Multiplicative ℤ :=
    FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = (0 : Fin 2) then (1 : ℤ) else 0))
  have hf : φ f = 1 := ex_f
  have killed : rowNormal f ≤ φ.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hf)
  constructor
  · intro inside
    have zero : ex (f*r) = 0 := killed inside
    rw [ex_mul, ex_f, ex_r] at zero
    omega
  · intro hit
    have eq := congrArg ex hit
    change ex (r*(f*r)) = ex e at eq
    have ex_e : ex e = 1 := by decide +kernel
    rw [ex_mul, ex_mul, ex_f, ex_r, ex_e] at eq
    omega

#print axioms two_move_example
#print axioms power_exit_must_use_outside
#print axioms power_exit_ordered
end AK3.Lift.NormalClosureReview
