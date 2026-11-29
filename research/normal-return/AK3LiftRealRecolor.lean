import AK3LiftRecolor
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.CharP.Two

/-! An actual recoloring of the real affine line at exponent one. -/
namespace AK3.Lift.RealRecolor
open Polynomial
open scoped Polynomial
open AK3.Lift.DeepReturn AK3.Lift.MiddleWord

private noncomputable def poly (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X^5 + (Polynomial.X^4 + Polynomial.X^3 - Polynomial.X - 1)

private theorem monic_poly (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  apply monic_X_pow_add
  compute_degree!

private theorem deg_poly (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree = 5 := by
  unfold poly
  compute_degree!

private theorem poly_irred : Irreducible (poly ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply (monic_poly ℤ).irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
  simp only [poly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]
  change Irreducible (poly (ZMod 2))
  let T : (ZMod 2)[X] := Polynomial.X
  have pne : poly (ZMod 2) ≠ 1 := fun h => by simpa [h] using deg_poly (ZMod 2)
  apply ((monic_poly _).irreducible_iff_lt_natDegree_lt pne).mpr
  intro q hq hdeg divides
  rw [Finset.mem_Ioc,deg_poly] at hdeg
  have short : q.natDegree < 3 := by omega
  have eq := q.as_sum_range_C_mul_X_pow' short
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one] at eq
  have no (A B : (ZMod 2)[X]) (id : A*poly (ZMod 2) + B*q = 1) : False := by
    have one : q ∣ 1 := id ▸ dvd_add (dvd_mul_of_dvd_right divides A) (dvd_mul_left q B)
    have hu := isUnit_of_dvd_one one
    have hz := hq.eq_one_of_isUnit hu
    simp [hz] at hdeg
  have two : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
  have coeff (n : ℕ) : q.coeff n = 0 ∨ q.coeff n = 1 := by
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact h _
  have casesD : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases casesD with d|d
  · have rep := hq.eq_X_add_C d
    rcases coeff 0 with z|z <;> rw [z] at rep
    · apply no 1 (T^4+T^3+T^2+1)
      rw [rep]; simp only [map_zero,add_zero]; unfold poly; dsimp [T]; ring_nf; simp [two,CharTwo.neg_one_eq_one]
    · apply no 1 (T^4+T^2+T)
      rw [rep]; simp only [map_one]; unfold poly; dsimp [T]; ring_nf; simp [two,CharTwo.neg_one_eq_one]
  · have lead := hq.coeff_natDegree
    rw [d] at lead
    simp only [lead,Polynomial.C_1,one_mul] at eq
    rcases coeff 0 with z|z <;> rcases coeff 1 with o|o <;> rw [z,o] at eq
    · apply no (T+1) (T^4+T+1)
      rw [eq]; simp only [map_zero,zero_mul,zero_add]; unfold poly; dsimp [T]; ring_nf; simp [two,CharTwo.neg_one_eq_one]
    · apply no 1 (T^3+T+1)
      rw [eq]; simp only [map_zero,map_one,one_mul,zero_add]; unfold poly; dsimp [T]; ring_nf; simp [two,CharTwo.neg_one_eq_one]
    · apply no T (T^4+T^3+T+1)
      rw [eq]; simp only [map_zero,map_one,zero_mul,add_zero]; unfold poly; dsimp [T]; ring_nf; simp [two]
    · apply no T (T^4+1)
      rw [eq]; simp only [map_one,one_mul]; unfold poly; dsimp [T]; ring_nf; simp [two]

private noncomputable abbrev realEval (a : ℝ) := Polynomial.aeval a (R := ℤ)
private noncomputable abbrev finiteEval := Polynomial.aeval (21 : ZMod 23) (R := ℤ)

private theorem specialization {a : ℝ} (root : realEval a (poly ℤ) = 0) {P Q : ℤ[X]}
    (eq : realEval a P = realEval a Q) : finiteEval P = finiteEval Q := by
  have integral : IsIntegral ℤ a := ⟨poly ℤ,monic_poly ℤ,root⟩
  have div := minpoly.isIntegrallyClosed_dvd integral root
  have assoc := (minpoly.irreducible integral).associated_of_dvd poly_irred div
  have minimal := eq_of_monic_of_associated (minpoly.monic integral) (monic_poly ℤ) assoc
  have h := minpoly.isIntegrallyClosed_dvd integral (show realEval a (P-Q) = 0 by simp [eq])
  rw [minimal] at h
  have modRoot : finiteEval (poly ℤ) = 0 := by simp [finiteEval,poly]; decide +kernel
  obtain ⟨v,hv⟩ := h
  apply sub_eq_zero.mp
  rw [← map_sub,hv,map_mul,modRoot,zero_mul]

private noncomputable def label (a t : ℝ) : Option (Fin 23) := by
  classical
  exact if h : ∃ P : ℤ[X], realEval a P = t then some (finiteEval h.choose) else none

private theorem label_eval {a : ℝ} (root : realEval a (poly ℤ) = 0) (P : ℤ[X]) :
    label a (realEval a P) = some (finiteEval P) := by
  classical
  have h : ∃ Q : ℤ[X], realEval a Q = realEval a P := ⟨P,rfl⟩
  rw [label,dite_eq_left h]
  exact congrArg (fun x : Fin 23 => some x) (specialization root h.choose_spec)

private theorem label_step {a : ℝ} (root : realEval a (poly ℤ) = 0) (t : ℝ) (d : ℤ) :
    label a (a*t+d) = (label a t).map (fun s => 21*s+(d : ZMod 23)) := by
  classical
  by_cases h : ∃ P : ℤ[X], realEval a P = t
  · obtain ⟨P,rfl⟩ := h
    let Q := Polynomial.X*P+Polynomial.C d
    have eq : realEval a Q = a*realEval a P+d := by simp [Q,realEval]
    rw [← eq,label_eval root,label_eval root]
    simp [Q,finiteEval]; rfl
  · have ha : a^5+(a^4+a^3-a-1) = 0 := by simpa [realEval,poly] using root
    let V : ℤ[X] := Polynomial.X^4+Polynomial.X^3+Polynomial.X^2-1
    have inv : realEval a V*a = 1 := by simp [V,realEval]; linarith only [ha]
    have out : ¬ ∃ Q : ℤ[X], realEval a Q = a*t+d := by
      rintro ⟨Q,eq⟩
      apply h
      refine ⟨V*(Q-Polynomial.C d),?_⟩
      rw [map_mul,map_sub (realEval a) Q,eq]
      rw [show realEval a (Polynomial.C d) = (d : ℝ) by simp [realEval]]
      rw [add_sub_cancel_right]
      rw [← mul_assoc,inv,one_mul]
    rw [label,dite_eq_right out,label,dite_eq_right h]; rfl

private noncomputable def tagged (a : ℝ) (z : ℝ × Bool) : Recolor.Point 23 ⊕ Bool :=
  match label a z.1 with
  | some s => Sum.inl (s,z.2)
  | none => Sum.inr z.2

private noncomputable def colored (g : Equiv.Perm ℝ) (flip : ℝ → Bool) : Equiv.Perm (ℝ × Bool) where
  toFun z := (g z.1, xor z.2 (flip z.1))
  invFun z := (g.symm z.1, xor z.2 (flip (g.symm z.1)))
  left_inv := by rintro ⟨t,c⟩; simp
  right_inv := by rintro ⟨t,c⟩; simp

private noncomputable def liftAction (a : ℝ) (ha : a ≠ 0) : F →* Equiv.Perm (ℝ × Bool) :=
  let base := MovingAffine.action a a ha ha
  FreeGroup.lift fun i => if i = 0 then colored (base X) (fun _ => false)
    else colored (base Y) (fun t => (label a t).elim false (fun s => (0x48334e : ℕ).testBit s.val))

private def extended : F →* Equiv.Perm (Recolor.Point 23 ⊕ Bool) :=
  (Equiv.Perm.sumCongrHom _ _).comp (Recolor.small.prod (1 : F →* Equiv.Perm Bool))

private theorem intertwines {P Q : Type*} (φ : F →* Equiv.Perm P) (ψ : F →* Equiv.Perm Q)
    (read : P → Q) (generators : ∀ i t, read (φ (FreeGroup.of i) t) = ψ (FreeGroup.of i) (read t))
    (w : F) : ∀ t, read (φ w t) = ψ w (read t) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => exact generators i
  | inv_of i ih =>
    intro t
    apply (ψ (FreeGroup.of i)).injective
    simp only [map_inv]
    change ψ _ (read ((φ _).symm t)) = ψ _ ((ψ _).symm _)
    rw [Equiv.apply_symm_apply]
    simpa only [Equiv.apply_symm_apply] using
      (ih ((φ (FreeGroup.of i)).symm t)).symm
  | mul v w hv hw => intro t; simp only [map_mul,Equiv.Perm.mul_apply,hv,hw]

private theorem projection {a : ℝ} (ha : a ≠ 0) (w : F) (z : ℝ × Bool) :
    (liftAction a ha w z).1 = MovingAffine.action a a ha ha w z.1 := by
  apply intertwines (liftAction a ha) (MovingAffine.action a a ha ha) Prod.fst _ w z
  intro i t
  fin_cases i <;> rfl

private theorem tag_action {a : ℝ} (ha : a ≠ 0) (root : realEval a (poly ℤ) = 0)
    (w : F) (z : ℝ × Bool) : tagged a (liftAction a ha w z) = extended w (tagged a z) := by
  apply intertwines (liftAction a ha) extended (tagged a) _ w z
  rintro i ⟨t,c⟩
  fin_cases i
  · change tagged a (a*t+0,xor c false) = _
    have eq := label_step root t 0
    simp only [Int.cast_zero,add_zero] at eq
    simp only [add_zero,Bool.xor_false,tagged,eq]
    cases h : label a t with
    | none => rfl
    | some s =>
      change Sum.inl (21*s,c) = (Sum.inl (21*s+0,xor c ((0:ℕ).testBit s.val)) : Recolor.Point 23 ⊕ Bool)
      simp
  · change tagged a (a*t+1,xor c ((label a t).elim false _)) = _
    have eq := label_step root t 1
    simp only [Int.cast_one] at eq
    simp only [tagged,eq]
    cases h : label a t with
    | some s => rfl
    | none => cases c <;> rfl

private theorem color_read {a : ℝ} (ha : a ≠ 0) (root : realEval a (poly ℤ) = 0)
    (w : F) (z : ℝ × Bool) : (liftAction a ha w z).2 =
    (label a z.1).elim z.2 (fun s => (Recolor.small w (s,z.2)).2) := by
  let read : Recolor.Point 23 ⊕ Bool → Bool := Sum.elim Prod.snd id
  have forget (q : ℝ × Bool) : read (tagged a q) = q.2 := by
    unfold tagged; cases label a q.1 <;> rfl
  rw [← forget (liftAction a ha w z),tag_action ha root]
  unfold tagged
  cases label a z.1 <;> rfl

set_option maxRecDepth 16000 in
/-- For the actual moving real affine base at k=1, the lift kills u on every
real coordinate and both colors, and its two readings at the origin differ. -/
theorem real_one :
    ∃ (a : ℝ) (ha : 0 < a) (χ : F →* Equiv.Perm (ℝ × Bool)),
      1/2 < a ∧ a < 1 ∧
      (∀ w z, (χ w z).1 = MovingAffine.action a a ha.ne' ha.ne' w z.1) ∧
      χ (powerCandidate 1) = 1 ∧
      χ (MovingAffine.loopAtZero 1 5 r) (0,false) = (0,true) ∧
      χ (MovingAffine.loopAtZero 1 1 e) (0,false) = (0,false) := by
  obtain ⟨a,lo,hi,res⟩ := MovingAffine.root 1
  rw [zpow_one] at res
  have ha : 0 < a := by linarith
  have factor : MovingAffine.residual a a = -a^2*(a^2-a+1)*(realEval a (poly ℤ)) := by
    simp [MovingAffine.residual,realEval,poly]; ring
  have quad : 0 < a^2-a+1 := by nlinarith [sq_nonneg (a-1/2)]
  have root := (mul_eq_zero.mp (factor.symm.trans res)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha.ne')) quad.ne')
  have at0 : label a 0 = some 0 := by
    have h := label_eval root (0 : ℤ[X])
    rw [map_zero,map_zero] at h
    exact h
  have base := MovingAffine.killed ha.ne' ha.ne' 1 (zpow_one a) res
  refine ⟨a,ha,liftAction a ha.ne',lo,hi,projection ha.ne',?_,?_,?_⟩
  · ext z : 1
    apply Prod.ext
    · rw [projection,base]; rfl
    · rw [color_read ha.ne' root,Recolor.small_images.1]
      cases label a z.1 <;> rfl
  · apply Prod.ext
    · rw [projection]
      change MovingAffine.action a a ha.ne' ha.ne' (MovingAffine.loopAtZero 1 5 r) 0 = 0
      exact (MovingAffine.loops_fix_origin ha.ne' ha.ne' 1 (zpow_one a)).1
    · rw [color_read ha.ne' root]
      change (label a 0).elim false _ = true
      rw [at0]; decide +kernel
  · apply Prod.ext
    · rw [projection]
      change MovingAffine.action a a ha.ne' ha.ne' (MovingAffine.loopAtZero 1 1 e) 0 = 0
      exact (MovingAffine.loops_fix_origin ha.ne' ha.ne' 1 (zpow_one a)).2
    · rw [color_read ha.ne' root]
      change (label a 0).elim false _ = false
      rw [at0]; decide +kernel

open Lean in
run_cmd do
  let axs ← Lean.collectAxioms ``real_one
  unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError m!"unexpected axioms for real_one: {axs}"
  logInfo m!"{ ``real_one }: {axs}"

end AK3.Lift.RealRecolor
