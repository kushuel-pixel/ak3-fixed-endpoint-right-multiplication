import AlternatingCenter
import SeparatedAACertificate

namespace AK3.SSeven.Endpoint.SeparatedAAExact

open Verify.AtomicSemantics
open AK3.Class31Route (groupRun_append undo undoMove undoRun undoStep)
open AlternatingCenter (multiplicationSchedule)
open AK3.PairedAAFivePoint (Cover Point phi endpoints_right)
open AK3.SeparatedAACertificate
set_option autoImplicit false
set_option maxRecDepth 16000

private def additionRow (m : Move) : Option Bool :=
  if aInc m = 1 then some true else if bInc m = 1 then some false else none

private theorem schedule_filter (ms : List Move) :
    multiplicationSchedule ms = ms.filterMap additionRow := rfl

private theorem schedule_cut (ms : List Move) (xs ys : List Bool) (v : Bool)
    (E : multiplicationSchedule ms = xs ++ v :: ys) :
    ∃ p m q, ms = p ++ m :: q ∧ multiplicationSchedule p = xs ∧ additionRow m = some v ∧ multiplicationSchedule q = ys := by
  induction ms generalizing xs with
  | nil =>
    cases xs <;> simp [multiplicationSchedule] at E
  | cons k ms ih =>
    cases T : additionRow k with
    | none =>
      have L : multiplicationSchedule ms = xs ++ v :: ys := by simpa [schedule_filter,List.filterMap_cons,T] using E
      obtain ⟨p,m,q,M,X,V,Y⟩ := ih _ L
      refine ⟨k::p,m,q,by simp only [List.cons_append,M],?_,V,Y⟩
      simpa [schedule_filter,List.filterMap_cons,T] using X
    | some b =>
      have L : b :: multiplicationSchedule ms = xs ++ v :: ys := by
        simpa [schedule_filter,List.filterMap_cons,T] using E
      cases xs with
      | nil =>
        have K := List.cons.inj L
        exact ⟨[],k,ms,rfl,rfl,T.trans (congrArg some K.1),K.2⟩
      | cons a xs =>
        have K := List.cons.inj L
        obtain ⟨p,m,q,M,X,V,Y⟩ := ih _ K.2
        refine ⟨k::p,m,q,by simp only [List.cons_append,M],?_,V,Y⟩
        simp [schedule_filter,T,K.1,← X]

private theorem schedule_reverse (ms : List Move) : multiplicationSchedule (undo ms) = (multiplicationSchedule ms).reverse := by
  have R : ∀ m, additionRow (undoMove m) = additionRow m := by intro m; cases m <;> rfl
  simp only [schedule_filter,undo,List.filterMap_map,Function.comp_def,R,List.filterMap_reverse]

private theorem schedule_cons (m : Move) (ms : List Move) :
    multiplicationSchedule (m :: ms) = (additionRow m).toList ++ multiplicationSchedule ms := by
  rw [schedule_filter, schedule_filter ms]
  cases R : additionRow m <;> simp [R]

private theorem bCount_eq_schedule (ms : List Move) :
    bCount ms = (multiplicationSchedule ms).count false := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [schedule_cons, List.count_append, bCount, ih]
    cases m <;> rfl

private theorem absent_row_cons (b : Bool) (m : Move) (ms : List Move)
    (H : b ∉ multiplicationSchedule (m :: ms)) :
    additionRow m ≠ some b ∧ b ∉ multiplicationSchedule ms := by
  rw [schedule_cons, List.mem_append, not_or] at H
  exact ⟨fun R => H.1 (by simp [R]), H.2⟩


private def PureGood (L : List ℤ) (g : Cover) : Prop :=
  g.right = 1 ∧ ∀ p, measure g p ∈ L

private def FixedGood (L : List ℤ) (g : Cover) : Prop :=
  ∃ p : Point, g.right p = p ∧ (∀ s : Point, g.right s = s → s = p) ∧
    measure g p ∈ L

private theorem pure_inv {L : List ℤ} (S : symmetric L) {g : Cover}
    (G : PureGood L g) : PureGood L g⁻¹ := by
  refine ⟨by simp [G.1], ?_⟩
  intro p
  rw [measure_inv]
  exact S _ (G.2 _)

private theorem pure_conj {L : List ℤ} (c : Cover) {g : Cover} (G : PureGood L g) :
    PureGood L (c * g * c⁻¹) := by
  refine ⟨by simp [G.1], ?_⟩
  intro p
  rw [measure_conj_pure _ _ G.1]
  exact G.2 _

private theorem fixed_inv {L : List ℤ} (S : symmetric L) {g : Cover}
    (G : FixedGood L g) : FixedGood L g⁻¹ := by
  obtain ⟨p, P, only, M⟩ := G
  refine ⟨p, ?_, ?_, ?_⟩
  · exact (congrArg g.right.symm P).symm.trans (g.right.symm_apply_apply p)
  · intro s H
    exact only s ((congrArg g.right H).symm.trans (g.right.apply_symm_apply s))
  · rw [measure_inv, P]
    exact S _ M

private theorem fixed_conj {L : List ℤ} (c : Cover) {g : Cover} (G : FixedGood L g) :
    FixedGood L (c * g * c⁻¹) := by
  obtain ⟨p, P, only, M⟩ := G
  refine ⟨c.right p, ?_, ?_, ?_⟩
  · change c.right (g.right (c.right.symm (c.right p))) = c.right p
    rw [Equiv.symm_apply_apply, P]
  · intro s H
    change c.right (g.right (c.right.symm s)) = s at H
    have J : g.right (c.right.symm s) = c.right.symm s := by
      simpa only [Equiv.symm_apply_apply] using congrArg c.right.symm H
    rw [← only (c.right.symm s) J, Equiv.apply_symm_apply]
  · simpa only [measure_conj_fixed _ _ _ P] using M

private theorem fixed_mul_pure {L R : List ℤ} {g h : Cover} (G : FixedGood R g)
    (H : PureGood L h) : FixedGood (sums R L) (g * h) := by
  obtain ⟨p, P, only, M⟩ := G
  have I : (g * h).right = g.right := by simp [H.1]
  refine ⟨p, by rw [I, P], fun s S => only s (by rwa [I] at S), ?_⟩
  rw [measure_mul]
  exact mem_sums.mpr ⟨_, M, _, H.2 _, rfl⟩

private theorem pure_mul_fixed {L R : List ℤ} {g h : Cover} (G : PureGood L g)
    (H : FixedGood R h) : FixedGood (sums R L) (g * h) := by
  obtain ⟨p, P, only, M⟩ := H
  have I : (g * h).right = h.right := by simp [G.1]
  have J : g.right.symm p = p := by rw [G.1]; rfl
  refine ⟨p, by rw [I, P], fun s S => only s (by rwa [I] at S), ?_⟩
  rw [measure_mul, J]
  exact mem_sums.mpr ⟨_, M, _, G.2 p, add_comm _ _⟩

private def atBoundary (L : List ℤ) (v : ℤ) (n : Nat) (s : GroupState) : Prop :=
  PureGood L (phi s.1) ∧ FixedGood (reach L v n) (phi s.2)

private theorem before_step (L : List ℤ) (v : ℤ) (n : Nat) (S : symmetric L)
    (m : Move) (s : GroupState) (X : additionRow m ≠ some true)
    (H : atBoundary L v n s) :
    atBoundary L v (n + bInc m) (groupStep m s) := by
  rcases s with ⟨p,q⟩
  obtain ⟨P,Q⟩ := H
  change PureGood L (phi p) at P
  change FixedGood (reach L v n) (phi q) at Q
  cases m with
  | m0 => exact ⟨by simpa only [groupStep, map_inv] using pure_inv S P, Q⟩
  | m1 => exact ⟨P, by simpa only [groupStep, map_inv, bInc, Nat.add_zero] using
      (fixed_inv (reach_symmetric L v S n) Q)⟩
  | m2 | m3 => simp [additionRow,aInc] at X
  | m4 => exact ⟨P, by simpa only [groupStep,map_mul,bInc,reach] using fixed_mul_pure Q P⟩
  | m5 => exact ⟨P, by simpa only [groupStep,map_mul,map_inv,bInc,reach] using
      (fixed_mul_pure Q (pure_inv S P))⟩
  | m6 => exact ⟨by simpa only [groupStep,map_mul,map_inv,Verify.X] using
      (pure_conj (phi Verify.x) P), Q⟩
  | m7 => exact ⟨by simpa only [groupStep,map_mul,map_inv,Verify.X,inv_inv] using
      (pure_conj (phi Verify.x)⁻¹ P), Q⟩
  | m8 => exact ⟨by simpa only [groupStep,map_mul,map_inv,Verify.Y] using
      (pure_conj (phi Verify.y) P), Q⟩
  | m9 => exact ⟨by simpa only [groupStep,map_mul,map_inv,Verify.Y,inv_inv] using
      (pure_conj (phi Verify.y)⁻¹ P), Q⟩
  | m10 => exact ⟨P, by simpa only [groupStep,map_mul,map_inv,Verify.X,bInc,Nat.add_zero] using
      (fixed_conj (phi Verify.x) Q)⟩
  | m11 => exact ⟨P, by simpa only [groupStep,map_mul,map_inv,Verify.X,inv_inv,bInc,Nat.add_zero] using
      (fixed_conj (phi Verify.x)⁻¹ Q)⟩
  | m12 => exact ⟨P, by simpa only [groupStep,map_mul,map_inv,Verify.Y,bInc,Nat.add_zero] using
      (fixed_conj (phi Verify.y) Q)⟩
  | m13 => exact ⟨P, by simpa only [groupStep,map_mul,map_inv,Verify.Y,inv_inv,bInc,Nat.add_zero] using
      (fixed_conj (phi Verify.y)⁻¹ Q)⟩

private theorem before_run (L : List ℤ) (v : ℤ) (S : symmetric L)
    (ms : List Move) (s : GroupState) (n : Nat)
    (X : true ∉ multiplicationSchedule ms) (H : atBoundary L v n s) :
    atBoundary L v (n + bCount ms) (groupRun ms s) := by
  induction ms generalizing s n with
  | nil => exact H
  | cons m tail ih =>
    obtain ⟨M,T⟩ := absent_row_cons true m tail X
    simpa only [groupRun,bCount,Nat.add_assoc] using ih _ _ T (before_step L v n S m s M H)

private theorem first_A (L : List ℤ) (v : ℤ) (S : symmetric L) (n : Nat)
    (m : Move) (s : GroupState) (X : additionRow m = some true)
    (H : atBoundary L v n s) :
    FixedGood (boundary L v n) (phi (groupStep m s).1) := by
  rcases s with ⟨p,q⟩
  obtain ⟨P,Q⟩ := H
  cases m <;> simp [additionRow,aInc,bInc] at X
  · simpa only [groupStep,map_mul,boundary] using pure_mul_fixed P Q
  · simpa only [groupStep,map_mul,map_inv,boundary] using
      (pure_mul_fixed P (fixed_inv (reach_symmetric L v S n) Q))

private theorem boundary_run (L : List ℤ) (v : ℤ) (S : symmetric L) (n : Nat)
    (ms : List Move) (m : Move) (s : GroupState)
    (M : additionRow m = some true) (Sch : multiplicationSchedule ms = List.replicate n false)
    (H : atBoundary L v 0 s) :
    FixedGood (boundary L v n) (phi (groupStep m (groupRun ms s)).1) := by
  have T := before_run L v S ms s 0 (by simp [Sch]) H
  rw [Nat.zero_add, bCount_eq_schedule, Sch, List.count_replicate_self] at T
  exact first_A L v S n m _ M T

private theorem middle_step (L : List ℤ) (S : symmetric L) (m : Move) (s : GroupState)
    (X : additionRow m ≠ some true) (H : FixedGood L (phi s.1)) :
    FixedGood L (phi (groupStep m s).1) := by
  rcases s with ⟨p,q⟩
  cases m with
  | m0 => simpa only [groupStep,map_inv] using fixed_inv S H
  | m2 | m3 => simp [additionRow,aInc] at X
  | m6 => simpa only [groupStep,map_mul,map_inv,Verify.X] using fixed_conj (phi Verify.x) H
  | m7 => simpa only [groupStep,map_mul,map_inv,Verify.X,inv_inv] using fixed_conj (phi Verify.x)⁻¹ H
  | m8 => simpa only [groupStep,map_mul,map_inv,Verify.Y] using fixed_conj (phi Verify.y) H
  | m9 => simpa only [groupStep,map_mul,map_inv,Verify.Y,inv_inv] using fixed_conj (phi Verify.y)⁻¹ H
  | _ => exact H

private theorem middle_run (L : List ℤ) (S : symmetric L) (ms : List Move) (s : GroupState)
    (X : true ∉ multiplicationSchedule ms) (H : FixedGood L (phi s.1)) :
    FixedGood L (phi (groupRun ms s).1) := by
  induction ms generalizing s with
  | nil => exact H
  | cons m tail ih =>
    obtain ⟨M,T⟩ := absent_row_cons true m tail X
    exact ih _ T (middle_step L S m s M H)

private theorem fixed_seed {g : Cover} (P : ∀ p : Point, g.right p = 2*p)
    {v : ℤ} (V : measure g 0 = v) (L : List ℤ) : FixedGood (reach L v 0) g := by
  refine ⟨0, ?_, ?_, ?_⟩
  · rw [P, mul_zero]
  · intro t T
    rw [P] at T
    exact (show ∀ p : Point, 2*p = p → p = 0 by decide +kernel) t T
  · rw [V]
    exact List.mem_append.mpr (Or.inl (by simp))

private theorem startGood : atBoundary startValues 1 0 fixedStart :=
  ⟨⟨Equiv.ext endpoints_right.1, endpoint_samples.1⟩,
    fixed_seed endpoints_right.2.2 endpoint_samples.2.2.1 _⟩

private theorem endGood : atBoundary endValues 697 0 fixedEnd :=
  ⟨⟨Equiv.ext endpoints_right.2.1, endpoint_samples.2.1⟩,
    fixed_seed endpoint_samples.2.2.2.2 endpoint_samples.2.2.2.1 _⟩

theorem no_two_A_group (ms : List Move) (left middle right : Nat)
    (S : multiplicationSchedule ms = List.replicate left false ++
      true :: (List.replicate middle false ++ true :: List.replicate right false))
    (B : left + right ≤ 2) : groupRun ms fixedStart ≠ fixedEnd := by
  intro H
  obtain ⟨pre, a, tail, M, Pre, RA, Rest⟩ :=
    schedule_cut ms (List.replicate left false)
      (List.replicate middle false ++ true :: List.replicate right false) true S
  obtain ⟨gap, b, post, K, Gap, RB, Post⟩ :=
    schedule_cut tail (List.replicate middle false) (List.replicate right false) true Rest
  have Cut : ms = pre ++ a :: (gap ++ b :: post) := by rw [M, K]
  let afterA := groupStep a (groupRun pre fixedStart)
  let beforeB := groupRun gap afterA
  let afterB := groupStep b beforeB
  have End : groupRun post afterB = fixedEnd := by
    simpa only [Cut, groupRun_append, groupRun, afterB, beforeB, afterA] using H
  have FromStart : FixedGood (boundary startValues 1 left) (phi afterA.1) :=
    boundary_run _ _ (pm_symmetric _) _ pre a _ RA Pre startGood
  have Left : FixedGood (boundary startValues 1 left) (phi beforeB.1) :=
    middle_run _ (sums_symmetric (reach_symmetric _ _ (pm_symmetric _) _) (pm_symmetric _))
      gap afterA (by simp [Gap]) FromStart
  have Back : groupRun (undo post) fixedEnd = afterB := by
    rw [← End]
    exact undoRun post afterB
  have UPost : multiplicationSchedule (undo post) = List.replicate right false := by
    rw [schedule_reverse, Post, List.reverse_replicate]
  have UB : additionRow (undoMove b) = some true := by
    cases b <;> exact RB
  have Right := boundary_run _ _ (pm_symmetric _) _ (undo post) (undoMove b) _
    UB UPost endGood
  rw [Back, undoStep] at Right
  obtain ⟨p, P, only, LP⟩ := Left
  obtain ⟨q, Q, _, RQ⟩ := Right
  rw [only q Q] at RQ
  exact no_join ⟨left, by omega⟩ ⟨right, by omega⟩ B _ LP RQ

private theorem group_return_of_word (ms : List Move)
    (H : wordRun ms AK3.Class31Route.S = inputPair) : groupRun ms fixedStart = fixedEnd := by
  rw [exact_seed.1] at H
  exact (eval_wordRun ms (fWord, rWord)).symm.trans (congrArg evalState H)

theorem no_two_A_word (ms : List Move) (left middle right : Nat)
    (S : multiplicationSchedule ms = List.replicate left false ++
      true :: (List.replicate middle false ++ true :: List.replicate right false))
    (B : left + right ≤ 2) : wordRun ms AK3.Class31Route.S ≠ inputPair :=
  fun H => no_two_A_group ms left middle right S B (group_return_of_word ms H)

theorem no_abbabb_word (ms : List Move)
    (S : multiplicationSchedule ms = [true,false,false,true,false,false]) :
    wordRun ms AK3.Class31Route.S ≠ inputPair :=
  no_two_A_word ms 0 2 2 S (by decide)

theorem no_babbab_word (ms : List Move)
    (S : multiplicationSchedule ms = [false,true,false,false,true,false]) :
    wordRun ms AK3.Class31Route.S ≠ inputPair :=
  no_two_A_word ms 1 2 1 S (by decide)

theorem no_bbabba_word (ms : List Move)
    (S : multiplicationSchedule ms = [false,false,true,false,false,true]) :
    wordRun ms AK3.Class31Route.S ≠ inputPair :=
  no_two_A_word ms 2 2 0 S (by decide)

#print axioms no_two_A_word

end AK3.SSeven.Endpoint.SeparatedAAExact
