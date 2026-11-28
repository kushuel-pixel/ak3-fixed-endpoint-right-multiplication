import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

namespace AK3.RestartSaturation
noncomputable section
variable {A : Type}

/-- Signed mass of a finite integer-valued edge chain. -/
def mass : (A →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)

theorem mass_single (a : A) (v : ℤ) : mass (Finsupp.single a v) = v :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem mass_nonneg (f : A →₀ ℤ) (h : ∀ a, 0 ≤ f a) : 0 ≤ mass f :=
  Finsupp.sum_nonneg (fun a _ => h a)

theorem mass_erase [DecidableEq A] (f : A →₀ ℤ) (a : A) :
    mass f = f a + mass (f.erase a) := by
  have e : Finsupp.single a (f a) + f.erase a = f := by
    ext x
    by_cases h : a=x
    · subst x
      simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.erase_same,add_zero]
    · simp only [Finsupp.add_apply,Finsupp.single_apply,Finsupp.erase_apply,ite_eq_right h,ite_eq_right (Ne.symm h),zero_add]
  conv_lhs => rw [← e,map_add,mass_single]

theorem coeff_le_mass [DecidableEq A] (f : A →₀ ℤ) (h : ∀ a, 0 ≤ f a) (a : A) :
    f a ≤ mass f := by
  rw [mass_erase f a]
  have e : 0 ≤ mass (f.erase a) := mass_nonneg _ (by
    intro x
    by_cases hx : a=x
    · subst x
      rw [Finsupp.erase_same]
    · rw [Finsupp.erase_apply,ite_eq_right (Ne.symm hx)]
      exact h x)
  omega

theorem of_mass_zero [DecidableEq A] (f : A →₀ ℤ) (h : ∀ a, 0 ≤ f a)
    (hm : mass f = 0) : f=0 := by
  ext x
  have b := coeff_le_mass f h x
  rw [hm] at b
  exact le_antisymm b (h x)

theorem exact_single [DecidableEq A] (f : A →₀ ℤ) (h : ∀ a, 0 ≤ f a)
    (a : A) (ha : f a = mass f) :
    f = Finsupp.single a (mass f) := by
  have he : mass (f.erase a) = 0 := by
    have E := mass_erase f a
    omega
  have h0 : f.erase a = 0 := of_mass_zero _ (by
    intro x
    by_cases hx : a=x
    · subst x
      rw [Finsupp.erase_same]
    · rw [Finsupp.erase_apply,ite_eq_right (Ne.symm hx)]
      exact h x) he
  ext x
  by_cases hx : a=x
  · subst x
    simpa only [Finsupp.single_eq_same] using ha
  · have hz := congrArg (fun g : A →₀ ℤ => g x) h0
    simpa only [Finsupp.erase_apply,Finsupp.zero_apply,Finsupp.single_apply,ite_eq_right hx,ite_eq_right (Ne.symm hx)] using hz

theorem unit_of_nonneg [DecidableEq A] (η : A →₀ ℤ) (hn : ∀ a, 0≤η a)
    (hη : mass η=1) : ∃ a, η=Finsupp.single a 1 := by
  have he : ∃ a, η a ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : η=0 := Finsupp.ext h
    rw [h0,map_zero] at hη
    omega
  obtain ⟨a,ha⟩ := he
  have b := coeff_le_mass η hn a
  have e : η a = mass η := by have := hn a; omega
  exact ⟨a,(exact_single η hn a e).trans (congrArg (Finsupp.single a) hη)⟩

/-- A nonunit signed chain with total signed mass 1 uses the entire
negative budget at one edge. No cancellation or support premise is assumed. -/
theorem counts_saturate [DecidableEq A] (p n η : A →₀ ℤ) (m : ℤ) (hm : 0<m)
    (hp : ∀ a, 0≤p a) (hn : ∀ a, 0≤n a)
    (pMass : mass p = 2*m) (nMass : mass n = m)
    (hEq : p-n = m • η) :
    mass η=1 ∧
    ((∃ a, η=Finsupp.single a 1) ∨
     ∃ a, n=Finsupp.single a m ∧ p a=0 ∧ η a=(-1) ∧
        (∀ b, p b=0 ∨ n b=0) ∧
        (∀ b, p b≠0 ∨ n b≠0 → η b≠0)) := by
  have e := congrArg (mass (A:=A)) hEq
  rw [map_sub,map_zsmul,pMass,nMass,Int.zsmul_eq_mul] at e
  have hη : mass η=1 := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    omega
  refine ⟨hη,?_⟩
  by_cases allNonneg : ∀ a, 0≤η a
  · exact Or.inl (unit_of_nonneg η allNonneg hη)
  · push Not at allNonneg
    obtain ⟨a,ha⟩ := allNonneg
    have point (b : A) : p b - n b = m*η b := by
      have := congrArg (fun f : A →₀ ℤ => f b) hEq
      simpa only [Finsupp.sub_apply,Finsupp.smul_apply,Int.zsmul_eq_mul] using this
    have hpoint := point a
    have hnB := coeff_le_mass n hn a
    have hp0 := hp a
    have bound : m*η a ≤ -m := by
      have hm' := mul_le_mul_of_nonneg_left (show η a ≤ -1 by omega) hm.le
      simpa only [mul_neg,mul_one] using hm'
    have hnE : n a = mass n := by omega
    have hpE : p a = 0 := by omega
    have hneg : η a = -1 := by
      apply mul_left_cancel₀ (ne_of_gt hm)
      rw [mul_neg,mul_one]
      omega
    have hsingle : n=Finsupp.single a m :=
      (exact_single n hn a hnE).trans (congrArg (Finsupp.single a) nMass)
    have zeroConf (b : A) : p b = 0 ∨ n b = 0 := by
      by_cases hb : a=b
      · exact Or.inl (hb ▸ hpE)
      · exact Or.inr (by rw [hsingle,Finsupp.single_apply,ite_eq_right hb])
    refine Or.inr ⟨a,hsingle,hpE,hneg,zeroConf,?_⟩
    intro b hb heq
    have eb := point b
    rw [heq,mul_zero] at eb
    rcases zeroConf b with h0 | h0 <;> omega

end
open Lean in
run_cmd do
  for d in [``mass,``unit_of_nonneg,``counts_saturate] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartSaturation
