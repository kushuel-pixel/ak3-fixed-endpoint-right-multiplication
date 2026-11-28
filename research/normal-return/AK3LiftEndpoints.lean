import AK3LiftHeisenberg
import EndpointProjection
import AK3SSevenReplayAll

/-! Fixed endpoint application against ACC-P000039, commit f778250.
The official 44 moves are from the ac-00399 rev2 submission. -/
namespace AK3.Lift.Endpoints
open Verify.AtomicSemantics AK3.SSeven AK3.SSeven.Endpoint
open AK3.EFactor (literal)
open FreeGroup (mk)
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

abbrev start : WordState := (fWord,rWord)
private def official : WordState := (literal "YXYxyx",literal "YYYYxxx")
private def bridge44 : List Move := [
  .m7,.m10,.m5,.m6,.m5,.m6,.m8,.m12,.m0,.m2,.m6,.m1,.m4,.m1,.m9,.m7,.m5,.m12,.m12,.m11,.m5,.m12,
  .m4,.m10,.m12,.m11,.m5,.m12,.m11,.m5,.m12,.m4,.m10,.m12,.m12,.m12,.m6,.m4,.m13,.m13,.m8,.m8,.m8,.m7]

private theorem back_to_official : wordRun (Class31Route.undo bridge44) start = official := by
  decide +kernel

private theorem kills_seed_kills_xy {H : Type*} [Group H] (ρ : Verify.F →* H)
    (hf : ρ (mk fWord) = 1) (hr : ρ (mk rWord) = 1) :
    ρ Verify.x = 1 ∧ ρ Verify.y = 1 := by
  have h := project_wordRun ρ (Class31Route.undo bridge44) start
  rw [back_to_official] at h
  have hs : project ρ (evalState start) = (1,1) := Prod.ext hf hr
  rw [hs, unit_pair_fixed] at h
  have r₁ : mk official.1 =
      (Verify.y*Verify.x*Verify.y)⁻¹ * (Verify.x*Verify.y*Verify.x) := by decide +kernel
  have r₂ : mk official.2 = (Verify.y^4)⁻¹ * Verify.x^3 := by decide +kernel
  have b : ρ (mk official.1) = 1 := congrArg Prod.fst h
  have e : ρ (mk official.2) = 1 := congrArg Prod.snd h
  rw [r₁, map_mul, map_inv, inv_mul_eq_one] at b
  rw [r₂, map_mul, map_inv, inv_mul_eq_one] at e
  exact braid_power_trivial _ _ (by simpa using b.symm) (by simpa using e.symm)

/-- In the common quotient the short exit word can be written into the empty row. -/
theorem exit_mem_seed_normalClosure :
    commonMap (mk eWord) ∈ Subgroup.normalClosure ({commonMap (mk fWord)} : Set Common) := by
  let N := Subgroup.normalClosure ({commonMap (mk fWord)} : Set Common)
  let q := QuotientGroup.mk' N
  let ρ := q.comp commonMap
  have hf : ρ (mk fWord) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hr : ρ (mk rWord) = 1 := by simp [ρ, common_r]
  have ⟨hx,hy⟩ := kills_seed_kills_xy ρ hf hr
  apply (QuotientGroup.eq_one_iff _).mp
  change ρ (mk eWord) = 1
  have e : mk eWord = Verify.x^2 * Verify.y⁻¹ * Verify.x⁻¹ * Verify.y := by decide +kernel
  simp [e, hx, hy]

private theorem common_generated :
    Subgroup.closure ({commonMap Verify.x,commonMap Verify.y} : Set Common) = ⊤ := by
  have generators : Set.range (FreeGroup.of : Fin 2 → Verify.F) = {Verify.x,Verify.y} := by
    ext g
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [Verify.x,Verify.y]
    · intro h
      rcases Set.mem_insert_iff.mp h with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  have h := FreeGroup.closure_range_of (Fin 2)
  rw [generators] at h
  have eq := (MonoidHom.map_closure commonMap ({Verify.x,Verify.y} : Set Verify.F)).symm
  rw [h, Subgroup.map_top_of_surjective commonMap (QuotientGroup.mk'_surjective RBNorm)] at eq
  simpa using eq

/-- An unconditional existence theorem for literal Move lists, replayed from the original S. -/
theorem exists_common_wordRun :
    ∃ ms : List Move, project commonMap (evalState (wordRun ms start)) =
      project commonMap (evalState inputPair) := by
  let x := commonMap Verify.x
  let y := commonMap Verify.y
  let u := commonMap (mk fWord)
  have path := NormalReturn.append_second_of_mem_normalClosure common_generated exit_mem_seed_normalClosure 1
  obtain ⟨pre, hp⟩ := reach_to_moves x y path
  have hs : project commonMap (evalState start) = (u,1) := Prod.ext rfl common_r
  have middle : imageRun x y pre (u,1) = project commonMap (evalState targetPair) := by
    simpa [targetPair, project, evalState, u] using hp
  refine ⟨pre ++ backwardMoves, ?_⟩
  rw [project_wordRun, hs]
  rw [show imageRun x y (pre ++ backwardMoves) (u,1) =
    imageRun x y backwardMoves (imageRun x y pre (u,1)) from List.foldl_append ..]
  rw [middle, ← project_wordRun, backward_exact]

/-- Exact residual criterion against the fixed word endpoint. -/
theorem exact_iff_errors_one (ms : List Move) :
    wordRun ms start = inputPair ↔ error (evalState (wordRun ms start)) (evalState inputPair) = (1,1) := by
  rw [error_one_iff]
  constructor
  · exact congrArg _
  · intro h
    have hs : ReducedState start := by
      constructor <;> apply FreeGroup.isReduced_iff_reduce_eq.mpr <;> decide +kernel
    rw [eval_wordRun] at h
    rw [wordRun_canonical ms _ hs, h]
    simp only [inputPair, evalState, FreeGroup.toWord_mk]
    decide +kernel

theorem common_iff_errors_in_kernel (ms : List Move) :
    project commonMap (evalState (wordRun ms start)) = project commonMap (evalState inputPair) ↔
      (error (evalState (wordRun ms start)) (evalState inputPair)).1 ∈ RBNorm ∧
      (error (evalState (wordRun ms start)) (evalState inputPair)).2 ∈ RBNorm := by
  rw [← error_mem_ker_iff, show commonMap.ker = RBNorm from QuotientGroup.ker_mk' RBNorm]

/-- Concrete coordinates, including their signs, for the two ordered pairs. -/
theorem endpoint_coordinates :
    project heisMap (evalState start) = (⟨0,-1,-3⟩,⟨1,0,-5⟩) ∧
    project heisMap (evalState inputPair) = (⟨0,-1,-3⟩,⟨1,0,-4⟩) := by
  constructor <;> apply Prod.ext <;>
    simp only [project, evalState, inputPair, heisMap, FreeGroup.lift_mk] <;> decide +kernel

private def coord (i : Fin 2) : Heis →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd (if i=0 then p.dx else p.dy)
  map_one' := by fin_cases i <;> rfl
  map_mul' _ _ := by fin_cases i <;> rfl

private theorem heis_exponent (g : Verify.F) (i : Fin 2) :
    (if i=0 then (heisMap g).dx else (heisMap g).dy) = Class31Height.exponent i g := by
  have eq : (coord i).comp heisMap =
      FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)) := by
    apply FreeGroup.ext_hom
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun eq g)

def jointMap := commonMap.prod heisMap

/-- Extend *any* common-quotient hit, keeping its entire prefix, to an exact
simultaneous hit in the common quotient and the integral Heisenberg group. -/
theorem extend_common_hit (ms : List Move)
    (hit : project commonMap (evalState (wordRun ms start)) = project commonMap (evalState inputPair)) :
    ∃ tail : List Move, project jointMap (evalState (wordRun (ms ++ tail) start)) =
      project jointMap (evalState inputPair) := by
  let s := evalState (wordRun ms start)
  have hc₁ : commonMap s.1 = commonMap (mk aWord) := congrArg Prod.fst hit
  have hc₂ : commonMap s.2 = 1 := (congrArg Prod.snd hit).trans common_b
  have e₁ : ey s.1 = -1 := (congrArg (fun g => (commonY g).toAdd) hc₁).trans ey_a
  have e₂ : ey s.2 = 0 := by
    have h := congrArg (fun g => (commonY g).toAdd) hc₂
    exact h.trans (congrArg Multiplicative.toAdd (map_one commonY))
  have det : (Class31Height.det s).natAbs = 1 := by
    change (Class31Height.det (evalState (wordRun ms start))).natAbs = 1
    rw [eval_wordRun, Class31Height.det_abs_run, start, ← exact_seed.1, Class31Height.S_det]
    decide
  change (ex s.1 * ey s.2 - ey s.1 * ex s.2).natAbs = 1 at det
  rw [e₁,e₂] at det
  simp only [mul_zero,neg_one_mul,sub_neg_eq_add,zero_add] at det
  have unit : ex s.2 = 1 ∨ ex s.2 = -1 := by omega
  have exH : (heisMap s.2).dx = ex s.2 := heis_exponent _ 0
  have eyH (g) : (heisMap g).dy = ey g := heis_exponent g 1
  obtain ⟨tail, ht⟩ := correct_projected_hit (commonMap Verify.x) (commonMap Verify.y)
    (commonMap (mk aWord)) (heisMap s.1) (heisMap s.2) ((eyH _).trans e₁) ((eyH _).trans e₂)
    (exH ▸ unit) (-3) (-4)
  have src : project jointMap s =
      ((commonMap (mk aWord), heisMap s.1),(1,heisMap s.2)) := by
    simp [project,jointMap,hc₁,hc₂]
  have dst : project jointMap (evalState inputPair) =
      ((commonMap (mk aWord),(⟨0,-1,-3⟩ : Heis)),(1,(⟨1,0,-4⟩ : Heis))) := by
    have h₁ := congrArg Prod.fst endpoint_coordinates.2
    have h₂ := congrArg Prod.snd endpoint_coordinates.2
    change heisMap (mk aWord) = _ at h₁
    change heisMap (mk bWord) = _ at h₂
    simp [project,jointMap,inputPair,evalState,common_b,h₁,h₂]
  refine ⟨tail, ?_⟩
  rw [raw_append, project_wordRun]
  change imageRun (commonMap Verify.x, heisMap Verify.x) (commonMap Verify.y, heisMap Verify.y) tail
    (project jointMap s) = _
  rw [heis_x, heis_y, src, dst]
  exact ht

theorem exists_joint_wordRun :
    ∃ ms : List Move, project jointMap (evalState (wordRun ms start)) = project jointMap (evalState inputPair) := by
  obtain ⟨ms,hit⟩ := exists_common_wordRun
  obtain ⟨tail, ht⟩ := extend_common_hit ms hit
  exact ⟨ms ++ tail, ht⟩

/-- The Heisenberg test alone already admits a one-move path. -/
theorem heis_one_move :
    project heisMap (evalState (wordRun [.m13] start)) = project heisMap (evalState inputPair) := by
  rw [project_wordRun, endpoint_coordinates.1, endpoint_coordinates.2, heis_x, heis_y]
  decide +kernel

/-- A concrete common loop changes the first free row and leaves the second in place. -/
theorem fixed_twist :
    project commonMap (evalState (wordRun twist inputPair)) = project commonMap (evalState inputPair) ∧
    project heisMap (evalState (wordRun twist inputPair)) = (⟨0,-1,-2⟩,⟨1,0,-4⟩) ∧
    wordRun twist inputPair ≠ inputPair := by
  have hc : project commonMap (evalState inputPair) = (commonMap (mk aWord),1) :=
    Prod.ext rfl common_b
  have hH : project heisMap (evalState (wordRun twist inputPair)) =
      (⟨0,-1,-2⟩,⟨1,0,-4⟩) := by
    rw [project_wordRun,endpoint_coordinates.2,heis_x,heis_y]
    decide +kernel
  refine ⟨?_, hH, ?_⟩
  · rw [project_wordRun,hc,twist_action]; simp
  · intro eq
    rw [eq,endpoint_coordinates.2] at hH
    exact (by decide : ((⟨0,-1,-3⟩ : Heis),(⟨1,0,-4⟩ : Heis)) ≠
      (⟨0,-1,-2⟩,⟨1,0,-4⟩)) hH

open Lean in
run_cmd do
  for n in [``project_wordRun, ``error_step, ``reach_to_moves, ``exists_common_wordRun,
            ``exact_iff_errors_one, ``common_iff_errors_in_kernel, ``heis_one_move,
            ``extend_common_hit, ``exists_joint_wordRun, ``fixed_twist] do
    let ax ← Lean.collectAxioms n
    unless ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {ax}"
    logInfo m!"{n}: {ax}"

end AK3.Lift.Endpoints
