import AK3LiftRowBlocks

/-! Reaching the short exit word in one row suffices for the original endpoint. -/
namespace AK3.Lift.ExitRow
open AK3.Class31Square AK3.SSeven.Endpoint AK3.Lift.DeepReturn AK3.Lift.RowBlocks
open AK3.Class31Entry (Reach flip)
open Verify.AtomicSemantics

/-- At any sufficiently large height i the horizontal part is a single
integral power of x. The height threshold can depend on the word. -/
private def Collected (w : F) : Prop :=
  ∃ d : ℤ, ∀ i : ℤ, d ≤ i → ∃ k : ℤ,
    piQ w = yQ^i * xQ^k * yQ^(ey w - i)

private theorem down (n : ℕ) : ∃ k : ℤ, (yQ^n)⁻¹*xQ*yQ^n = xQ^k := by
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨2*k,?_⟩
    calc
      _ = yQ⁻¹*((yQ^n)⁻¹*xQ*yQ^n)*yQ := by rw [pow_succ]; group
      _ = (yQ⁻¹*xQ*yQ)^k := by rw [h]; simpa only [inv_inv] using (conj_zpow (a := yQ⁻¹) (b := xQ) (i := k)).symm
      _ = xQ^(2*k) := by rw [q_square,← pow_two]; exact (zpow_mul xQ 2 k).symm

private theorem collected_x : Collected Verify.x := by
  refine ⟨0,fun i hi => ?_⟩
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨k,h⟩ := down n
  refine ⟨k,?_⟩
  change xQ = yQ^(n:ℤ) * xQ^k * yQ^(0-(n:ℤ))
  rw [zero_sub,zpow_neg,zpow_natCast,← h]; group

private theorem collected_y : Collected Verify.y := by
  refine ⟨0,fun i _ => ⟨0,?_⟩⟩
  change yQ = yQ^i * xQ^(0:ℤ) * yQ^(1-i)
  rw [zpow_zero,mul_one,← zpow_add,show i+(1-i)=1 by omega,zpow_one]

private theorem collected_inv {w : F} (h : Collected w) : Collected w⁻¹ := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d-ey w,fun i hi => ?_⟩
  obtain ⟨k,hk⟩ := hd (i+ey w) (by omega)
  refine ⟨-k,?_⟩
  rw [map_inv,hk,ey_inv,mul_inv_rev,mul_inv_rev,← zpow_neg,← zpow_neg,← zpow_neg,
    show -(ey w-(i+ey w)) = i by omega,show -(i+ey w) = -ey w-i by omega,mul_assoc]

private theorem collected_mul {u v : F} (hu : Collected u) (hv : Collected v) : Collected (u*v) := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨max d (b+ey u),fun i hi => ?_⟩
  obtain ⟨k,hk⟩ := hd i (le_trans (le_max_left ..) hi)
  obtain ⟨l,hl⟩ := hb (i-ey u) (by have := le_trans (le_max_right ..) hi; omega)
  refine ⟨k+l,?_⟩
  rw [map_mul,hk,hl,ey_mul,show ey u-i = -(i-ey u) by omega,zpow_neg,
    show ey v-(i-ey u) = ey u+ey v-i by omega,zpow_add xQ]
  group

private theorem collected (w : F) : Collected w := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨0,fun i _ => ⟨0,?_⟩⟩
    change piQ 1 = yQ^i * xQ^(0:ℤ) * yQ^(0-i)
    simp
  | of i => fin_cases i <;> first | exact collected_x | exact collected_y
  | inv_of i h => exact collected_inv h
  | mul u v hu hv => exact collected_mul hu hv

/-- Every height-one word in the exit quotient is conjugate to y. -/
theorem height_one_class (w : F) (hw : ey w = 1) : IsConj yQ (piQ w) := by
  obtain ⟨d,hd⟩ := collected w
  obtain ⟨k,hk⟩ := hd d le_rfl
  have square : yQ⁻¹ * xQ^k * yQ = xQ^k * xQ^k := by
    calc
      _ = (yQ⁻¹*xQ*yQ)^k := by simpa only [inv_inv] using (conj_zpow (a := yQ⁻¹) (b := xQ) (i := k)).symm
      _ = xQ^k*xQ^k := by rw [q_square,← pow_two,← zpow_natCast xQ 2,← zpow_mul,← zpow_add]; congr 1; omega
  have hy : IsConj yQ (xQ^k*yQ) := isConj_iff.mpr ⟨_,conjugate_normalized _ _ square⟩
  apply hy.trans
  refine isConj_iff.mpr ⟨yQ^d,?_⟩
  rw [hk,hw,zpow_sub,zpow_one]; group

private theorem inverse_conj {G : Type*} [Group G] {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨g,by simpa [mul_assoc] using congrArg Inv.inv hg⟩

/-- Whenever e has been reached, every admissible mate can be replaced by f
while e stays fixed throughout the new block. -/
theorem finish_with_exit_fixed (u : F) (hu : ey u = 1 ∨ ey u = -1) : Block e u f := by
  apply (block_iff_matches ..).mpr
  have target := height_one_class f⁻¹ (by rw [ey_inv,ey_f]; decide)
  rw [map_inv] at target
  rcases hu with h|h
  · refine ⟨true,?_⟩
    change IsConj (piQ u⁻¹) (piQ f)
    rw [map_inv]
    simpa only [inv_inv] using inverse_conj ((height_one_class u h).symm.trans target)
  · have src := height_one_class u⁻¹ (by rw [ey_inv,h]; decide)
    rw [map_inv] at src
    refine ⟨false,?_⟩
    change IsConj (piQ u) (piQ f)
    simpa only [inv_inv] using inverse_conj (src.symm.trans target)

theorem finish_iff_height (u : F) : Block e u f ↔ ey u = 1 ∨ ey u = -1 := by
  refine ⟨?_,finish_with_exit_fixed u⟩
  intro h
  have he : yExp e = 1 := by decide +kernel
  obtain ⟨neg,conj⟩ := matches_in_image yExp he ((block_iff_matches ..).mp h)
  have eq := congrArg Multiplicative.toAdd (isConj_iff_eq.mp conj)
  change ey (Class31Entry.flip u neg) = ey f at eq
  rw [ey_f] at eq
  cases neg
  · exact Or.inr eq
  · change ey u⁻¹ = -1 at eq
    rw [ey_inv] at eq
    exact Or.inl (by omega)

open AK3.SSeven (inputPair)

/-- Completely arbitrary official prefix; the current first row need
not be specified or compared with f. -/
theorem fixed_endpoint_iff_second_exit :
    (∃ ms, wordRun ms Endpoints.start = inputPair) ↔
      ∃ ms, (groupRun ms (f,r)).2 = e := by
  rw [fixed_endpoint_iff_chain,← reach_iff_chain]
  constructor
  · rintro ⟨ms,h⟩
    exact ⟨ms,congrArg Prod.snd h⟩
  · rintro ⟨ms,h⟩
    let u := (groupRun ms (f,r)).1
    have atExit : Reach (f,r) (u,e) := ⟨ms,Prod.ext rfl h⟩
    have height := Class31Height.mate_height u (Or.inl atExit)
    have finish := (block_iff_matches ..).mp (finish_with_exit_fixed u height)
    exact Class31Entry.reach_trans atExit ((reach_iff_chain ..).mpr (.single (.first finish)))

/-- In the free group itself, one row is e up to orientation and conjugation. -/
def HasExit (s : GroupState) : Prop :=
  (∃ neg, IsConj (Class31Entry.flip s.1 neg) e) ∨ (∃ neg, IsConj (Class31Entry.flip s.2 neg) e)

theorem fixed_endpoint_iff_either_exit :
    (∃ ms, wordRun ms Endpoints.start = inputPair) ↔ ∃ ms, HasExit (groupRun ms (f,r)) := by
  rw [fixed_endpoint_iff_second_exit]
  constructor
  · rintro ⟨ms,eq⟩
    exact ⟨ms,Or.inr ⟨false,eq ▸ IsConj.refl _⟩⟩
  · rintro ⟨ms,hit⟩
    let s := groupRun ms (f,r)
    have start : Reach (f,r) s := ⟨ms,rfl⟩
    have can {a b : F} (path : Reach (f,r) (a,b))
        (last : ∃ neg, IsConj (Class31Entry.flip b neg) e) : ∃ ns, (groupRun ns (f,r)).2 = e := by
      have fix : Chain (a,b) (a,e) := .single (.second (matches_of_signed_conj a last))
      obtain ⟨ns,hn⟩ := Class31Entry.reach_trans path ((reach_iff_chain ..).mpr fix)
      exact ⟨ns,congrArg Prod.snd hn⟩
    rcases hit with h|h
    · exact can (Class31Entry.reach_trans start (Class31Entry.reach_swap s.1 s.2)) h
    · exact can start h

/-- A sufficient and necessary form for a global obstruction. Its concrete
construction is open. Closure only needs to be proved for the two row rules. -/
theorem nonreach_iff_separator :
    (¬ ∃ ms, wordRun ms Endpoints.start = inputPair) ↔
    ∃ P : GroupState → Prop, P (f,r) ∧ (∀ s, P s → ¬ HasExit s) ∧
      ∀ ⦃s t⦄, Change s t → P s → P t := by
  rw [fixed_endpoint_iff_either_exit]
  constructor
  · intro avoid
    refine ⟨Chain (f,r),.refl,?_,fun {_ _} edge path => path.tail edge⟩
    intro s path h
    obtain ⟨ms,rfl⟩ := (reach_iff_chain ..).mpr path
    exact avoid ⟨ms,h⟩
  · rintro ⟨P,start,avoid,closed⟩ ⟨ms,h⟩
    have keep {t : GroupState} (path : Chain (f,r) t) : P t := by
      induction path with
      | refl => exact start
      | tail _ edge ih => exact closed edge ih
    exact avoid _ (keep ((reach_iff_chain ..).mp ⟨ms,rfl⟩)) h

/-- The third block is automatic once the first two matches hold. -/
theorem three_blocks_iff_two_matches :
    ThreeBlocks ↔ ∃ u : F, Matches r f u ∧ Matches u r e := by
  rw [three_blocks_iff]
  constructor
  · rintro ⟨u,h,k,_⟩
    exact ⟨u,h,k⟩
  · rintro ⟨u,h,k⟩
    have path : Chain (f,r) (u,e) := (Relation.ReflTransGen.single (.first h)).tail (.second k)
    have height := Class31Height.mate_height u (Or.inl ((reach_iff_chain ..).mpr path))
    exact ⟨u,h,k,(block_iff_matches ..).mp (finish_with_exit_fixed u height)⟩

open Lean in
run_cmd do
  for n in [``height_one_class,``finish_with_exit_fixed,``finish_iff_height,
      ``fixed_endpoint_iff_second_exit,
      ``fixed_endpoint_iff_either_exit,``nonreach_iff_separator,``three_blocks_iff_two_matches] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axs}"
    logInfo m!"{n}: {axs}"

end AK3.Lift.ExitRow
