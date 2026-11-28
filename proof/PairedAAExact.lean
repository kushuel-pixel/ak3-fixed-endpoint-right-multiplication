import AlternatingCenter
import SignedScheduleCheck
import PairedAAFivePoint

namespace AK3.SSeven.Endpoint.PairedAAExact

open Verify.AtomicSemantics
open AK3.Class31Route (groupRun_append undo undoMove undoRun)
open AK3.SignedScheduleCheck
open AlternatingCenter (multiplicationSchedule)
open scoped commutatorElement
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

private theorem shear_trace_rows (ms : List Move) (g : Gauge) :
    (shearTrace ms g).map Prod.fst = multiplicationSchedule ms := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih =>
    rw [shearTrace, List.map_append, ih]
    rcases g with ⟨ga, gb⟩
    cases m <;> cases ga <;> cases gb <;> rfl

private theorem shear_trace_unit_signs (ms : List Move) (g : Gauge) :
    ∀ e ∈ (shearTrace ms g).map Prod.snd, e = 1 ∨ e = -1 := by
  induction ms generalizing g with
  | nil => simp [shearTrace]
  | cons m ms ih =>
    intro e H
    rw [shearTrace, List.map_append, List.mem_append] at H
    rcases H with H | H
    · rcases g with ⟨ga, gb⟩
      cases m <;> cases ga <;> cases gb <;> simp_all [effects, withSign]
    · exact ih _ e H

private theorem switch_append (ms ns : List Move) (g : Gauge) :
    switchTrace (ms ++ ns) g = switchTrace ns (switchTrace ms g) := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih => exact ih (after m g)

private theorem shear_append (ms ns : List Move) (g : Gauge) :
    shearTrace (ms ++ ns) g = shearTrace ms g ++ shearTrace ns (switchTrace ms g) := by
  induction ms generalizing g with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append, shearTrace, switchTrace, ih, List.append_assoc]

private theorem unit_sign_boolean (e : Int) (H : e = 1 ∨ e = -1) :
    ∃ b : Bool, e = withSign b 1 := by
  rcases H with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem empty_shear (ms : List Move) (g : Gauge) (S : multiplicationSchedule ms = []) :
    shearTrace ms g = [] := by
  have H := (shear_trace_rows ms g).trans S
  exact List.map_eq_nil_iff.mp H

private theorem A_shear (m : Move) (g : Gauge) (R : additionRow m = some true) :
    ∃ b : Bool, effects m g = [(true, withSign b 1)] := by
  rcases g with ⟨x, y⟩
  cases m <;> cases x <;> cases y <;> simp_all [additionRow, aInc, bInc, effects, withSign]

private theorem zip_trace (es : List (Bool × Int)) :
    (es.map Prod.fst).zip (es.map Prod.snd) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨row, sign⟩
    simp [ih]

private theorem mem_signs (es : List Int) (H : ∀ e ∈ es, e = 1 ∨ e = -1) :
    es ∈ signs es.length := by
  induction es with
  | nil => simp [signs]
  | cons e es ih =>
    have T := ih fun s hs => H s (by simp [hs])
    rw [List.length_cons, signs]
    rcases H e (by simp) with rfl | rfl
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨es, T, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨es, T, rfl⟩)

private theorem paired_return (ms : List Move) (name : String)
    (S : multiplicationSchedule ms = schedule name) (P : pairedCheck name = true)
    (H : groupRun ms fixedStart = fixedEnd) :
    switchTrace ms (false, false) = (false, false) ∧
      (((shearTrace ms (false, false)).filter (·.1)).map Prod.snd).sum = 0 := by
  let trace := shearTrace ms (false, false)
  let es := trace.map Prod.snd
  have Rows : trace.map Prod.fst = schedule name := (shear_trace_rows _ _).trans S
  have Zip : (schedule name).zip es = trace := by rw [← Rows]; exact zip_trace _
  have Len : es.length = (schedule name).length := by simp [es, ← Rows]
  have Mem : es ∈ signs (schedule name).length := by
    rw [← Len]
    exact mem_signs _ (shear_trace_unit_signs _ _)
  have R : run (schedule name) es = gauged (switchTrace ms (false, false)) identity := by
    rw [run, Zip]
    exact signed_return _ H
  have G := fixed_inversion_parity _ H
  have Valid : (run (schedule name) es == identity || run (schedule name) es == negativeIdentity) = true := by
    rw [R]
    generalize switchTrace ms (false, false) = g at G ⊢
    rcases g with ⟨x, y⟩
    cases x <;> cases y <;> simp_all [gauged, withSign, identity, negativeIdentity]
  unfold pairedCheck at P
  have C := List.all_eq_true.mp P es Mem
  have K : run (schedule name) es = identity ∧
      (((trace.filter (·.1)).map Prod.snd).sum = 0) := by
    simpa [Valid, Zip] using C
  have E := R.symm.trans K.1
  refine ⟨?_, K.2⟩
  generalize switchTrace ms (false, false) = g at E ⊢
  rcases g with ⟨x, y⟩
  cases x <;> cases y <;> simp_all [gauged, withSign, identity]

private theorem no_A_trace (ms : List Move) (g : Gauge) (S : true ∉ multiplicationSchedule ms) :
    (shearTrace ms g).filter (·.1) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e E h
  apply S
  rw [← shear_trace_rows ms g]
  exact List.mem_map.mpr ⟨e, E, h⟩

/-- The effective signs at the two A steps, tied to the actual cut in the tape. -/
private theorem center_signs (pre gap post : List Move) (a b : Move)
    (HP : true ∉ multiplicationSchedule pre)
    (H0 : additionRow a = some true) (HG : multiplicationSchedule gap = [])
    (H1 : additionRow b = some true) (HQ : true ∉ multiplicationSchedule post)
    (name : String) (S : multiplicationSchedule (pre ++ a :: (gap ++ b :: post)) = schedule name)
    (P : pairedCheck name = true)
    (H : groupRun (pre ++ a :: (gap ++ b :: post)) fixedStart = fixedEnd) :
    let g0 := switchTrace pre (false, false)
    let g1 := after a g0
    let g2 := switchTrace gap g1
    let g3 := after b g2
    ∃ a0 a1 : Bool, effects a g0 = [(true, withSign a0 1)] ∧
      effects b g2 = [(true, withSign a1 1)] ∧
      switchTrace post g3 = (false, false) ∧ withSign a1 1 = -(withSign a0 1) := by
  let g0 := switchTrace pre (false, false)
  let g1 := after a g0
  let g2 := switchTrace gap g1
  let g3 := after b g2
  obtain ⟨p, AP⟩ := A_shear a g0 H0
  obtain ⟨q, AQ⟩ := A_shear b g2 H1
  have ⟨G, R⟩ := paired_return _ name S P H
  rw [switch_append, switchTrace, switch_append, switchTrace] at G
  rw [shear_append, shearTrace, shear_append, shearTrace] at R
  change (((shearTrace pre (false, false) ++
    (effects a g0 ++ (shearTrace gap g1 ++ (effects b g2 ++ shearTrace post g3)))).filter
      (·.1)).map Prod.snd).sum = 0 at R
  simp [List.filter_append, AP, AQ, empty_shear gap g1 HG, no_A_trace pre (false, false) HP,
    no_A_trace post g3 HQ] at R
  exact ⟨p, q, AP, AQ, G, by omega⟩

private theorem schedule_cons (m : Move) (ms : List Move) :
    multiplicationSchedule (m :: ms) = (additionRow m).toList ++ multiplicationSchedule ms := by
  rw [schedule_filter, schedule_filter ms]
  cases R : additionRow m <;> simp [R]

private def orient (flip : Bool) (x : Verify.F) : Verify.F := if flip then x⁻¹ else x

private def firstRow (g : Gauge) (s : GroupState) : Verify.F := orient g.1 (s.1)
private def secondRow (g : Gauge) (s : GroupState) : Verify.F := orient g.2 (s.2)

private def signedFactor (e : Int) (q : Verify.F) : Verify.F := if e = 1 then q else q⁻¹

private theorem first_step_no_A (m : Move) (g : Gauge) (s : GroupState) (R : additionRow m ≠ some true) :
    IsConj (firstRow g s) (firstRow (after m g) (groupStep m s)) := by
  rcases s with ⟨p, q⟩
  rcases g with ⟨a, b⟩
  cases m <;> cases a <;>
    simp_all [additionRow, aInc, bInc, after, firstRow, orient, groupStep,
      Verify.X, Verify.Y, mul_inv_rev, mul_assoc]
  all_goals
    first
    | (refine ⟨1, ?_⟩; group; done)
    | (refine ⟨Verify.x, ?_⟩; group; done)
    | (refine ⟨(Verify.x)⁻¹, ?_⟩; group; done)
    | (refine ⟨Verify.y, ?_⟩; group; done)
    | (refine ⟨(Verify.y)⁻¹, ?_⟩; group)

private theorem second_step_no_B (m : Move) (g : Gauge) (s : GroupState) (R : additionRow m ≠ some false) :
    IsConj (secondRow g s) (secondRow (after m g) (groupStep m s)) := by
  rcases s with ⟨p, q⟩
  rcases g with ⟨a, b⟩
  cases m <;> cases b <;>
    simp_all [additionRow, aInc, bInc, after, secondRow, orient, groupStep,
      Verify.X, Verify.Y, mul_inv_rev, mul_assoc]
  all_goals
    first
    | (refine ⟨1, ?_⟩; group; done)
    | (refine ⟨Verify.x, ?_⟩; group; done)
    | (refine ⟨(Verify.x)⁻¹, ?_⟩; group; done)
    | (refine ⟨Verify.y, ?_⟩; group; done)
    | (refine ⟨(Verify.y)⁻¹, ?_⟩; group)

private theorem absent_row_cons (b : Bool) (m : Move) (ms : List Move)
    (H : b ∉ multiplicationSchedule (m :: ms)) :
    additionRow m ≠ some b ∧ b ∉ multiplicationSchedule ms := by
  rw [schedule_cons, List.mem_append, not_or] at H
  exact ⟨fun R => H.1 (by simp [R]), H.2⟩

private theorem first_run_no_A (ms : List Move) (g : Gauge) (s : GroupState)
    (R : true ∉ multiplicationSchedule ms) :
    IsConj (firstRow g s) (firstRow (switchTrace ms g) (groupRun ms s)) := by
  induction ms generalizing g s with
  | nil => exact IsConj.refl _
  | cons m ms ih =>
    obtain ⟨M, T⟩ := absent_row_cons true m ms R
    exact (first_step_no_A m g s M).trans (ih (after m g) (groupStep m s) T)

private theorem second_run_no_B (ms : List Move) (g : Gauge) (s : GroupState)
    (R : false ∉ multiplicationSchedule ms) :
    IsConj (secondRow g s) (secondRow (switchTrace ms g) (groupRun ms s)) := by
  induction ms generalizing g s with
  | nil => exact IsConj.refl _
  | cons m ms ih =>
    obtain ⟨M, T⟩ := absent_row_cons false m ms R
    exact (second_step_no_B m g s M).trans (ih (after m g) (groupStep m s) T)

private theorem swap_product_conj (x y : Verify.F) : IsConj (x * y) (y * x) :=
  isConj_iff.mpr ⟨x⁻¹, by group⟩

private theorem oriented_A_step (m : Move) (g : Gauge) (s : GroupState) (e : Int)
    (E : effects m g = [(true, e)]) :
    IsConj (firstRow g s * signedFactor e (secondRow g s))
      (firstRow (after m g) (groupStep m s)) ∧
      secondRow (after m g) (groupStep m s) = secondRow g s := by
  rcases s with ⟨p, q⟩
  rcases g with ⟨a, b⟩
  cases m <;> cases a <;> cases b <;> simp [effects, withSign] at E
  all_goals subst e
  all_goals
    simp [signedFactor, firstRow, secondRow, orient, after, groupStep, mul_inv_rev]
    first
    | exact isConj_iff.mp (swap_product_conj _ _)
    | (refine ⟨1, ?_⟩; group)

private theorem inverse_conjugate {x y : Verify.F} (H : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨c, C⟩ := isConj_iff.mp H
  exact isConj_iff.mpr ⟨c, by rw [← conj_inv, C]⟩

private theorem signedFactor_conj (e : Int) {x y : Verify.F} (H : IsConj x y) :
    IsConj (signedFactor e x) (signedFactor e y) := by
  by_cases E : e = 1
  · simpa only [signedFactor, E, ite_true] using H
  · simpa only [signedFactor, E, ite_false] using inverse_conjugate H

private theorem signedFactor_opposite (b : Bool) (q : Verify.F) :
    signedFactor (-(withSign b 1)) q = (signedFactor (withSign b 1) q)⁻¹ := by
  cases b <;> simp [signedFactor, withSign]

private theorem normalized_discrepancy {p q mid v : Verify.F}
    (F : IsConj (FreeGroup.mk fWord) p) (U : IsConj (p * q) mid)
    (V : IsConj q⁻¹ v) (T : IsConj (mid * v) (FreeGroup.mk aWord)) :
    ∃ d u h : Verify.F, (FreeGroup.mk fWord)⁻¹ * (d * FreeGroup.mk aWord * d⁻¹) = u * ⁅q,h⁆ * u⁻¹ := by
  obtain ⟨j, J⟩ := isConj_iff.mp F
  obtain ⟨c, C⟩ := isConj_iff.mp U
  obtain ⟨k, K⟩ := isConj_iff.mp V
  obtain ⟨e, E⟩ := isConj_iff.mp T
  let d := j⁻¹ * c⁻¹ * e⁻¹
  let x := j⁻¹
  let y := j⁻¹ * c⁻¹ * k
  have W : (FreeGroup.mk fWord)⁻¹ * (d * (FreeGroup.mk aWord) * d⁻¹) = (x * q * x⁻¹) * (y * q⁻¹ * y⁻¹) := by
    rw [← E, ← C, ← J, ← K]
    dsimp [d, x, y]
    group
    simp only [← FreeGroup.inv_mk, inv_mul_cancel, one_mul]
  exact ⟨d, x, x⁻¹ * y, W.trans (opposite_conjugates_comm q x y)⟩

open AK3.PairedAAFivePoint (phi uniqueFixed uniqueFixed_inv uniqueFixed_conj
  obstruction_free endpoints_right r_uniqueFixed)

private def beforeValid (s : GroupState) : Prop :=
  (phi s.1).right = 1 ∧ uniqueFixed (phi s.2).right

private theorem step_before (m : Move) (s : GroupState)
    (R : additionRow m ≠ some true) (H : beforeValid s) :
    beforeValid (groupStep m s) := by
  rcases s with ⟨p,q⟩
  obtain ⟨F,Q⟩ := H
  change (phi p).right = 1 at F
  change uniqueFixed (phi q).right at Q
  cases m with
  | m0 => exact ⟨by simp [groupStep, F], Q⟩
  | m1 => exact ⟨F, by simpa [groupStep] using uniqueFixed_inv _ Q⟩
  | m2 | m3 => simp [additionRow, aInc] at R
  | m4 | m5 => exact ⟨F, by simpa [groupStep, F] using Q⟩
  | m6 | m7 | m8 | m9 => exact ⟨by simp [groupStep, F, Verify.X, Verify.Y], Q⟩
  | m10 => exact ⟨F, by simpa [groupStep, Verify.X] using
      (uniqueFixed_conj (phi Verify.x).right _ Q)⟩
  | m11 => exact ⟨F, by simpa [groupStep, Verify.X] using
      (uniqueFixed_conj (phi Verify.x).right⁻¹ _ Q)⟩
  | m12 => exact ⟨F, by simpa [groupStep, Verify.Y] using
      (uniqueFixed_conj (phi Verify.y).right _ Q)⟩
  | m13 => exact ⟨F, by simpa [groupStep, Verify.Y] using
      (uniqueFixed_conj (phi Verify.y).right⁻¹ _ Q)⟩

private theorem run_before (ms : List Move) (s : GroupState)
    (R : true ∉ multiplicationSchedule ms) (H : beforeValid s) :
    beforeValid (groupRun ms s) := by
  induction ms generalizing s with
  | nil => exact H
  | cons m tail ih =>
    obtain ⟨M,T⟩ := absent_row_cons true m tail R
    exact ih _ T (step_before _ _ M H)

private theorem before_start : beforeValid fixedStart :=
  ⟨Equiv.ext endpoints_right.1, r_uniqueFixed⟩

private theorem paired_schedule_name (left right : Nat) (L : 0 < left) (R : 0 < right)
    (N : left + right = 4) :
    ∃ name, schedule name = List.replicate left false ++ true :: true :: List.replicate right false ∧
      pairedCheck name = true := by
  have casesLeft : left = 1 ∨ left = 2 ∨ left = 3 := by omega
  rcases casesLeft with rfl | rfl | rfl
  · have E : right = 3 := by omega
    subst right
    exact ⟨"BAABBB", rfl, paired_exponents.1⟩
  · have E : right = 2 := by omega
    subst right
    exact ⟨"BBAABB", rfl, paired_exponents.2.1⟩
  · have E : right = 1 := by omega
    subst right
    exact ⟨"BBBAAB", rfl, paired_exponents.2.2⟩

theorem no_paired_group (ms : List Move) (left right : Nat)
    (H : groupRun ms fixedStart = fixedEnd)
    (S : multiplicationSchedule ms = List.replicate left false ++ true :: true :: List.replicate right false)
    (L : 0 < left) (R : 0 < right) (N : left + right = 4) : False := by
  obtain ⟨name, NS, Check⟩ := paired_schedule_name left right L R N
  obtain ⟨pre, a, tail, M, Pre, RA, Rest⟩ :=
    schedule_cut ms (List.replicate left false) (true :: List.replicate right false) true S
  obtain ⟨gap, b, post, K, Gap, RB, Post⟩ :=
    schedule_cut tail [] (List.replicate right false) true Rest
  have Cut : ms = pre ++ a :: (gap ++ b :: post) := by rw [M, K]
  have CutSchedule :
      multiplicationSchedule (pre ++ a :: (gap ++ b :: post)) = schedule name :=
    Cut ▸ S.trans NS.symm
  obtain ⟨a0, a1, EA, EB, G, Opp⟩ := center_signs pre gap post a b
    (by simp [Pre]) RA Gap RB (by simp [Post]) name CutSchedule Check (Cut ▸ H)
  let g0 := switchTrace pre (false, false)
  let g1 := after a g0
  let g2 := switchTrace gap g1
  let g3 := after b g2
  let s0 := groupRun pre fixedStart
  let s1 := groupStep a s0
  let s2 := groupRun gap s1
  let s3 := groupStep b s2
  have End : groupRun post s3 = fixedEnd := by
    simpa only [Cut, groupRun_append, groupRun] using H
  have A1 := oriented_A_step a g0 s0 (withSign a0 1) EA
  have A2 := oriented_A_step b g2 s2 (withSign a1 1) EB
  have gapF : IsConj (firstRow g1 s1) (firstRow g2 s2) :=
    first_run_no_A gap g1 s1 (by simp [Gap])
  have gapS : IsConj (secondRow g1 s1) (secondRow g2 s2) :=
    second_run_no_B gap g1 s1 (by simp [Gap])
  have R : IsConj (firstRow g3 s3) (firstRow (switchTrace post g3) (groupRun post s3)) :=
    first_run_no_A post g3 s3 (by simp [Post])
  have GaugedEnd : switchTrace post g3 = (false, false) := G
  rw [GaugedEnd, End] at R
  have leftFirst : IsConj (FreeGroup.mk fWord) (firstRow g0 s0) :=
    first_run_no_A pre (false, false) fixedStart (by simp [Pre])
  let q := signedFactor (withSign a0 1) (secondRow g0 s0)
  let v := signedFactor (withSign a1 1) (secondRow g2 s2)
  have U : IsConj (firstRow g0 s0 * q) (firstRow g2 s2) := A1.1.trans gapF
  have V : IsConj q⁻¹ v := by
    have S0 : secondRow g1 s1 = secondRow g0 s0 := A1.2
    rw [S0] at gapS
    have V0 : IsConj (signedFactor (withSign a1 1) (secondRow g0 s0)) v :=
      signedFactor_conj (withSign a1 1) gapS
    have E0 : signedFactor (withSign a1 1) (secondRow g0 s0) = q⁻¹ := by
      rw [Opp, signedFactor_opposite]
    exact E0 ▸ V0
  have T : IsConj (firstRow g2 s2 * v) (FreeGroup.mk aWord) := A2.1.trans R

  obtain ⟨d,u,h,E⟩ := normalized_discrepancy leftFirst U V T
  have Q0 := (run_before pre fixedStart (by simp [Pre]) before_start).2
  have Q : uniqueFixed (phi q).right := by
    dsimp only [q, signedFactor, secondRow, orient]
    by_cases E0 : withSign a0 1 = 1 <;>
      cases g0.2 <;> simp [E0] <;>
      first | exact Q0 | exact uniqueFixed_inv _ Q0
  exact obstruction_free q h d u Q E

private theorem group_return_of_word (ms : List Move)
    (H : wordRun ms AK3.Class31Route.S = inputPair) : groupRun ms fixedStart = fixedEnd := by
  rw [exact_seed.1] at H
  exact (eval_wordRun ms (fWord, rWord)).symm.trans (congrArg evalState H)

/-- The BBAABB condition for the actual word-level S-to-(a,b) tape. -/
theorem no_paired_word (ms : List Move) (left right : Nat)
    (S : multiplicationSchedule ms = List.replicate left false ++ true :: true :: List.replicate right false)
    (L : 0 < left) (R : 0 < right) (N : left + right = 4) :
    wordRun ms AK3.Class31Route.S ≠ inputPair :=
  fun H => no_paired_group ms left right (group_return_of_word ms H) S L R N

theorem no_baabbb_word (ms : List Move)
    (S : multiplicationSchedule ms = [false, true, true, false, false, false]) :
    wordRun ms AK3.Class31Route.S ≠ inputPair :=
  no_paired_word ms 1 3 S (by decide) (by decide) (by decide)

theorem no_bbaabb_word (ms : List Move)
    (S : multiplicationSchedule ms = [false, false, true, true, false, false]) :
    wordRun ms AK3.Class31Route.S ≠ inputPair :=
  no_paired_word ms 2 2 S (by decide) (by decide) (by decide)

theorem no_bbbaab_word (ms : List Move)
    (S : multiplicationSchedule ms = [false, false, false, true, true, false]) :
    wordRun ms AK3.Class31Route.S ≠ inputPair :=
  no_paired_word ms 3 1 S (by decide) (by decide) (by decide)

#print axioms no_paired_word

end AK3.SSeven.Endpoint.PairedAAExact
