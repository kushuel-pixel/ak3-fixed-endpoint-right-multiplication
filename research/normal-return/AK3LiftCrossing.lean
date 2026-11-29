import AK3LiftFeedback

/-! One explicit conjugation after the two-multiplication repair, independent
of the finite target group and of the homomorphism into it. -/
namespace AK3.Lift.Crossing
open Verify.AtomicSemantics AK3.SSeven AK3.Lift.DeepReturn AK3.Lift.Feedback
open scoped commutatorElement
set_option maxRecDepth 16000

def bridge (n : ℕ) : F := ⁅(depthWord n)^35, X⁆
def exitWord (n : ℕ) : F :=
  bridge n * (near n * addition n) * (bridge n)⁻¹

private theorem old_power (n : ℕ) : combined n ((depthWord n)^35) = 1 := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)) ?_
  · change π n ((depthWord n)^35) = 1
    have hz : π n (depthWord n) = 1 := (QuotientGroup.eq_one_iff _).mpr (depthWord_mem n)
    rw [map_pow,hz,one_pow]
  · change seven ((depthWord n)^35) = 1
    rw [map_pow,seven_depthWord]; decide +kernel
  · change five ((depthWord n)^35) = 1
    rw [map_pow,five_depthWord]; decide +kernel
  · change ten ((depthWord n)^35) = 1
    rw [map_pow]; rcases ten_depthWord n with h|h <;> rw [h] <;> decide +kernel
  · change probe ((depthWord n)^35) = 1
    rw [map_pow,probe_depth]; decide +kernel

theorem preserves_tests (n : ℕ) : combined n (exitWord n) = combined n e := by
  have h := congrArg Prod.snd (repair_hits_all n)
  rw [(repair_exact n).1] at h
  have hb : combined n (bridge n) = 1 := by simp [bridge,map_commutatorElement,old_power]
  change combined n (near n * addition n) = combined n e at h
  unfold exitWord
  rw [map_mul,map_mul,map_inv,hb,one_mul,inv_one,mul_one,h]

private theorem relation {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1) :
    (φ X * φ Y * (φ X)⁻¹)^4 = (φ Y)^3 := by
  rw [f_form,map_mul,map_inv,mul_inv_eq_one] at hf
  simp only [map_mul,map_inv,map_pow] at hf
  rw [conj_pow,← hf]
  group

/-- The conjugating element for the uncorrected word e*k collapses to y⁻³
when y commutes with its x-conjugate. -/
private theorem frame {G : Type*} [Group G] (y v : G) (h : Commute y v) (hr : v^4 = y^3) :
    y^35*(v^35)⁻¹*(y^(-14:ℤ)*v^3) = y^(-3:ℤ) := by
  calc
    _ = y^35*((v^35)⁻¹*y^(-14:ℤ))*v^3 := by group
    _ = y^35*(y^(-14:ℤ)*(v^35)⁻¹)*v^3 := by rw [((h.symm.pow_left 35).inv_left.zpow_right (-14)).eq]
    _ = y^21*(v^4)^(-8:ℤ) := by group
    _ = _ := by rw [hr]; group

private theorem exit_power {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1)
    (hc : Commute (φ Y) (φ X * φ Y * (φ X)⁻¹)) :
    φ e * (φ Y)^4 = (φ Y)^3 * φ e := by
  let x := φ X
  let y := φ Y
  let v := x*y*x⁻¹
  have hr : v^4 = y^3 := relation φ hf
  have hv : Commute y v := hc
  change φ e * y^4 = y^3 * φ e
  have he : φ e = x*(v⁻¹*y) := by
    rw [e_form]; simp only [map_mul,map_inv,map_pow]; dsimp [v,x,y]; rw [pow_two]; group
  have commute4 : Commute (v⁻¹*y) (y^4) :=
    ((hv.symm.inv_left).mul_left (Commute.refl y)).pow_right 4
  rw [he,← hr]; dsimp [v] at ⊢; rw [conj_pow]
  change x*(v⁻¹*y)*y^4 = x*y^4*x⁻¹*(x*(v⁻¹*y))
  rw [mul_assoc,commute4.eq]; group

theorem crossing_of_commute {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1)
    (hc : Commute (φ Y) (φ X * φ Y * (φ X)⁻¹)) (n : ℕ) : φ (exitWord n) = φ e := by
  let x := φ X
  let y := φ Y
  let v := x*y*x⁻¹
  have hr : v^4 = y^3 := relation φ hf
  have hv : Commute y v := hc
  let fac := QuotientGroup.lift fNormal φ
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hf))
  have hk : φ (depthWord n) = y := congrArg fac (depthWord_image n)
  have ha : φ (addition n) = 1 := by simp only [addition,map_mul,map_inv,hf]; group
  have hb : φ (bridge n) * φ (mixed n) = y^(-3:ℤ) := by
    simp only [bridge,commutatorElement_def,mixed,map_mul,map_inv,map_pow,map_zpow,hk]
    change y^35*x*(y^35)⁻¹*x⁻¹*(y^(-14:ℤ)*v^3) = _
    rw [show y^35*x*(y^35)⁻¹*x⁻¹ = y^35*(v^35)⁻¹ by
      dsimp [v]; rw [conj_pow]; group]
    exact frame _ _ hv hr
  have hmove : φ e*y^4 = y^3*φ e := exit_power φ hf hc
  calc
    φ (exitWord n) = (φ (bridge n)*φ (mixed n))*(φ e*y)*(φ (bridge n)*φ (mixed n))⁻¹ := by
      simp only [exitWord,near,map_mul,map_inv,hk,ha]; group
    _ = y^(-3:ℤ)*(φ e*y^4) := by rw [hb]; group
    _ = _ := by rw [hmove]; group

/-- Finite order of y suffices even when the ambient group is infinite. -/
private theorem finite_commute {G : Type*} [Group G] (x y : G) (hy : IsOfFinOrder y)
    (hr : (x*y*x⁻¹)^4 = y^3) : Commute y (x*y*x⁻¹) := by
  have hs : SemiconjBy x (y^4) (y^3) := by
    change x*y^4 = y^3*x
    rw [← hr,conj_pow]; group
  have he := hs.orderOf_eq x
  have d3 := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf y) 3)
  have d4 := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf y) 4)
  rw [← hy.orderOf_pow] at d3 d4
  rw [he] at d4
  have hd := Nat.eq_of_mul_eq_mul_left ((hy.pow (n := 3)).orderOf_pos) (d3.trans d4.symm)
  have h4 := Nat.gcd_dvd_right (orderOf y) 4
  rw [← hd] at h4
  have h1 : Nat.gcd (orderOf y) 3 ∣ 1 := Nat.dvd_sub h4 (Nat.gcd_dvd_right _ 3)
  have cop : Nat.Coprime 3 (orderOf y) := Nat.Coprime.symm (Nat.dvd_one.mp h1)
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (x := y) cop
  have c : Commute (y^3) (x*y*x⁻¹) := hr ▸ (Commute.refl _).pow_left 4
  simpa only [hm] using c.pow_left m

theorem exit_power_of_finite_order {G : Type*} [Group G] (φ : F →* G) (hf : φ f = 1)
    (hy : IsOfFinOrder (φ Y)) : φ e * (φ Y)^4 = (φ Y)^3 * φ e :=
  exit_power φ hf (finite_commute _ _ hy (relation φ hf))

theorem finite_exit_power {G : Type*} [Group G] [Finite G] (φ : F →* G) (hf : φ f = 1) :
    φ e * (φ Y)^4 = (φ Y)^3 * φ e :=
  exit_power_of_finite_order φ hf (isOfFinOrder_of_finite _)

theorem finite_crossing {G : Type*} [Group G] [Finite G] (φ : F →* G)
    (hf : φ f = 1) (n : ℕ) : φ (exitWord n) = φ e :=
  crossing_of_commute φ hf (finite_commute _ _ (isOfFinOrder_of_finite _) (relation φ hf)) n

/-- A second action on eleven points, with x a reflection. -/
def mirror : F →* DihedralGroup 11 := FreeGroup.lift
  fun i => if i = 0 then DihedralGroup.sr 0 else DihedralGroup.r 1

private theorem mirror_depth (n : ℕ) :
    ∃ j : ZMod 11, j ≠ 0 ∧ mirror (depthWord n) = .r j := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨j,hj,h⟩ := ih
    rw [depthWord,map_commutatorElement,map_inv,map_pow,h]
    have step : ∀ a : ZMod 11, a ≠ 0 →
        ∃ b : ZMod 11, b ≠ 0 ∧ ⁅(mirror liftX)⁻¹,(DihedralGroup.r a)^3⁆ = .r b := by
      decide +kernel
    exact step j hj

theorem mirror_miss (n : ℕ) : mirror (exitWord n) ≠ mirror e := by
  obtain ⟨j,hj,h⟩ := mirror_depth n
  have hidden_id : mirror (Feedback.hidden n) = 1 := by
    simp only [Feedback.hidden,map_commutatorElement,map_mul,map_inv,h]
    exact (by decide +kernel : ∀ a : ZMod 11,
      ⁅DihedralGroup.r a, mirror Y * .r a * (mirror Y)⁻¹⁆ = 1) j
  have added_id : mirror (addition n) = 1 := by
    simp only [addition,map_mul,map_inv,hidden_id]; group
  let value (a : ZMod 11) : DihedralGroup 11 :=
    let k := DihedralGroup.r a
    let b := ⁅k^35, mirror X⁆
    let g := k^(-14:ℤ)*(mirror X*k*(mirror X)⁻¹)^3
    b*(g*(mirror e*k)*g⁻¹)*b⁻¹
  have hn : mirror (exitWord n) = value j := by
    simp only [exitWord,near,bridge,mixed,map_commutatorElement,map_mul,map_inv,
      map_pow,map_zpow,h,added_id,mul_one,value]
  rw [hn]
  exact (by decide +kernel : ∀ a : ZMod 11, a ≠ 0 → value a ≠ mirror e) j hj

/-- One official prefix works for every finite image killing f at once.
The same fixed suffix then transports both equalities and the mirror discrepancy. -/
theorem crossing_route (n : ℕ) :
    ∃ pre : List Move, evalState (wordRun pre Endpoints.start) = (f,exitWord n) ∧
      project (combined n) (evalState (wordRun (pre ++ backwardMoves) Endpoints.start)) =
        project (combined n) (evalState inputPair) ∧
      (∀ (G : Type) [Group G] [Finite G] (φ : F →* G), φ f = 1 →
        project φ (evalState (wordRun (pre ++ backwardMoves) Endpoints.start)) =
          project φ (evalState inputPair)) ∧
      project mirror (evalState (wordRun (pre ++ backwardMoves) Endpoints.start)) ≠
        project mirror (evalState inputPair) := by
  obtain ⟨p,hp⟩ := finite_depth_exit n
  obtain ⟨t,ht⟩ := Class31Map.conj_second (mixed n) f (e*depthWord n)
  obtain ⟨b,hb⟩ := Class31Map.conj_second (bridge n) f (near n*addition n)
  let pre := ((p ++ t) ++ repair n) ++ b
  have pre_hit : evalState (wordRun pre Endpoints.start) = (f,exitWord n) := by
    dsimp [pre]
    rw [raw_append,eval_wordRun,raw_append,eval_wordRun,raw_append,eval_wordRun,hp,ht]
    change groupRun b (groupRun (repair n) (f,near n)) = _
    rw [(repair_exact n).1]; exact hb
  have transport {G : Type} [Group G] (φ : F →* G) (h : φ (exitWord n) = φ e) :
      project φ (evalState (wordRun (pre ++ backwardMoves) Endpoints.start)) =
      project φ (evalState inputPair) := by
    have same : project φ (evalState (wordRun pre Endpoints.start)) = project φ (evalState targetPair) := by
      rw [pre_hit]; exact Prod.ext rfl h
    rw [raw_append,project_wordRun,same,← project_wordRun,backward_exact]
  refine ⟨pre,pre_hit,transport _ (preserves_tests n),fun G _ _ φ hf =>
    transport _ (finite_crossing φ hf n),?_⟩
  intro hit
  rw [raw_append,← backward_exact] at hit
  have same := image_suffix_injective _ mirror backwardMoves _ _ hit
  rw [pre_hit] at same
  exact mirror_miss n (congrArg Prod.snd same)

open Lean in
run_cmd do
  for name in [``preserves_tests, ``crossing_of_commute, ``finite_crossing,
      ``mirror_miss, ``crossing_route] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {name}: {axioms}"
    logInfo m!"{name}: {axioms}"

end AK3.Lift.Crossing
