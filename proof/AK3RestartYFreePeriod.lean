import AK3RestartYFreeSmooth
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

namespace AK3.RestartFreeY
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartCoset
noncomputable section

variable (J : Subgroup fQuot) (c : Cos J)

def Fix (g : fQuot) : Prop := rightMove J g c = c
def Period (n : ℤ) : Prop := Fix J c (fy^n)

theorem fix_one : Fix J c 1 := rightMove_one J c

theorem fix_mul {g h : fQuot} (hg : Fix J c g) (hh : Fix J c h) : Fix J c (g*h) := by
  unfold Fix at *
  rwa [rightMove_mul,hg]

theorem fix_inv {g : fQuot} (hg : Fix J c g) : Fix J c g⁻¹ := by
  unfold Fix at *
  calc
    _ = rightMove J g⁻¹ (rightMove J g c) := congrArg (rightMove J g⁻¹) hg.symm
    _ = _ := by rw [← rightMove_mul,mul_inv_cancel,rightMove_one]

theorem fix_zpow (g : fQuot) (hg : Fix J c g) (n : ℤ) : Fix J c (g^n) := by
  have nat : ∀ k : ℕ, Fix J c (g^k) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact fix_one J c
    | succ k ih => rw [pow_succ]; exact fix_mul J c ih hg
  cases n with
  | ofNat k => exact nat k
  | negSucc k =>
      rw [show Int.negSucc k = -((k+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
      exact fix_inv J c (nat _)

theorem period_add {m n : ℤ} (hm : Period J c m) (hn : Period J c n) : Period J c (m+n) := by
  unfold Period at *
  rw [zpow_add]
  exact fix_mul J c hm hn

theorem period_neg {n : ℤ} (h : Period J c n) : Period J c (-n) := by
  unfold Period at *
  rw [zpow_neg]
  exact fix_inv J c h

theorem period_sub {m n : ℤ} (hm : Period J c m) (hn : Period J c n) : Period J c (m-n) := by
  rw [sub_eq_add_neg]
  exact period_add J c hm (period_neg J c hn)

theorem period_mul_right {m : ℤ} (h : Period J c m) (k : ℤ) : Period J c (m*k) := by
  unfold Period at *
  rw [zpow_mul]
  exact fix_zpow J c _ h k

theorem period_eq_of_sub (n m : ℤ) (h : Period J c (n-m)) :
    rightMove J (fy^n) c = rightMove J (fy^m) c := by
  have e : fy^n = fy^(n-m) * fy^m := by rw [← zpow_add]; congr 1; omega
  have hf : rightMove J (fy^(n-m)) c = c := h
  rw [e,rightMove_mul,hf]

theorem period_sub_of_eq (n m : ℤ)
    (h : rightMove J (fy^n) c = rightMove J (fy^m) c) : Period J c (n-m) := by
  change rightMove J (fy^(n-m)) c = c
  calc
    _ = rightMove J (fy^(-m)) (rightMove J (fy^n) c) := by
      rw [← rightMove_mul,← zpow_add]; congr 2
    _ = _ := by rw [h,← rightMove_mul,← zpow_add,add_neg_cancel,zpow_zero,rightMove_one]

theorem period_34 (hU : Fix J c Up) (k : ℤ) :
    Period J c (3*k) ↔ Period J c (4*k) := by
  have e := comm_power_int Up 3 4 up_shift k
  have hU' : rightMove J Up c = c := hU
  have e' : rightMove J Up (rightMove J (fy^(3*k)) c) =
      rightMove J (fy^(4*k)) c := by
    rw [← rightMove_mul,e,rightMove_mul,hU']
  change (rightMove J (fy^(3*k)) c = c) ↔ (rightMove J (fy^(4*k)) c = c)
  constructor
  · intro h
    rw [← e',h,hU']
  · intro h
    apply (rightPerm J Up).injective
    change rightMove J Up (rightMove J (fy^(3*k)) c) = rightMove J Up c
    rw [hU',e',h]

theorem coprime_period (hU : Fix J c Up) {n : ℤ} (hn : n ≠ 0)
    (hp : Period J c n) :
    ∃ d : ℕ, 0<d ∧ Period J c (d:ℤ) ∧ Nat.Coprime 3 d ∧ Nat.Coprime 4 d := by
  classical
  have ex : ∃ d : ℕ, 0<d ∧ Period J c (d:ℤ) := by
    refine ⟨n.natAbs,Int.natAbs_pos.mpr hn,?_⟩
    rcases Int.natAbs_eq n with e | e
    · exact Eq.mp (congrArg (Period J c) e) hp
    · have eh : (n.natAbs:ℤ) = -n := by omega
      rw [eh]
      exact period_neg J c hp
  let d := Nat.find ex
  have hspec : 0<d ∧ Period J c (d:ℤ) := Nat.find_spec ex
  have no2 : ¬ 2 ∣ d := by
    rintro ⟨k,hk⟩
    have hdk : (d:ℤ) = 2*(k:ℤ) := by exact_mod_cast hk
    have h2 : Period J c (2*(k:ℤ)) := hdk ▸ hspec.2
    have h4 := period_add J c h2 h2
    have h3 := (period_34 J c hU (k:ℤ)).2 (by convert h4 using 1; omega)
    have hkP : Period J c (k:ℤ) := by convert period_sub J c h3 h2 using 1; omega
    have min : d ≤ k := Nat.find_min' ex ⟨by omega,hkP⟩
    omega
  have no3 : ¬ 3 ∣ d := by
    rintro ⟨k,hk⟩
    have hdk : (d:ℤ) = 3*(k:ℤ) := by exact_mod_cast hk
    have h3 : Period J c (3*(k:ℤ)) := hdk ▸ hspec.2
    have h4 := (period_34 J c hU (k:ℤ)).1 h3
    have hkP : Period J c (k:ℤ) := by convert period_sub J c h4 h3 using 1; omega
    have min : d ≤ k := Nat.find_min' ex ⟨by omega,hkP⟩
    omega
  refine ⟨d,hspec.1,hspec.2,Nat.prime_three.coprime_iff_not_dvd.mpr no3,?_⟩
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr no2).pow_left 2

theorem orbit_multiple (d a : ℕ) (hd : Period J c (d:ℤ)) (ha : Nat.Coprime a d)
    (n : ℤ) : ∃ k : ℤ, rightMove J (fy^n) c = rightMove J (fy^((a:ℤ)*k)) c := by
  have e := Nat.gcd_eq_gcd_ab a d
  rw [show Nat.gcd a d = 1 from ha] at e
  change (1:ℤ) = (a:ℤ)*Nat.gcdA a d + (d:ℤ)*Nat.gcdB a d at e
  refine ⟨Nat.gcdA a d * n, period_eq_of_sub J c _ _ ?_⟩
  have h : n - (a:ℤ)*(Nat.gcdA a d*n) = (d:ℤ)*(Nat.gcdB a d*n) := by
    calc
      _ = 1*n - (a:ℤ)*(Nat.gcdA a d*n) := by rw [one_mul]
      _ = _ := by rw [e]; ring
  rw [h]
  exact period_mul_right J c hd _

theorem smooth_coprime {a d : ℕ} (ha : Smooth a) (h3 : Nat.Coprime 3 d)
    (h4 : Nat.Coprime 4 d) : Nat.Coprime a d := by
  obtain ⟨r,s,rfl⟩ := ha
  exact Nat.coprime_mul_iff_left.mpr ⟨h3.pow_left r,h4.pow_left s⟩

end
open Lean in
run_cmd do
  for n in [``period_34,``coprime_period,``orbit_multiple,``smooth_coprime] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFreeY
