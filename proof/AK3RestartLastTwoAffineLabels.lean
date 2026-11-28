import AK3RestartPointLabels

namespace AK3.RestartLastTwo.AffineLabels

def reflect : Equiv.Perm ℤ where
  toFun t := -t
  invFun t := -t
  left_inv t := neg_neg t
  right_inv t := neg_neg t

def shift (d : ℤ) : Equiv.Perm ℤ where
  toFun t := t+d
  invFun t := t-d
  left_inv t := add_sub_cancel_right t d
  right_inv t := sub_add_cancel t d

theorem shift_add (a b : ℤ) : shift a * shift b = shift (a+b) := by
  ext t
  change t+b+a=t+(a+b)
  omega

theorem shift_inv (a : ℤ) : (shift a)⁻¹=shift (-a) := by
  ext t
  change t-a=t+(-a)
  omega

theorem shift_zero : shift 0=1 := by
  ext t
  exact add_zero t

theorem shift_pow (d : ℤ) (m : ℕ) : (shift d)^m=shift ((m:ℤ)*d) := by
  induction m with
  | zero => rw [pow_zero,Int.natCast_zero,zero_mul,shift_zero]
  | succ m ih => rw [pow_succ,ih,shift_add,Int.natCast_succ,add_mul,one_mul]

theorem shift_zpow (d e : ℤ) : (shift d)^e=shift (e*d) := by
  cases e with
  | ofNat m =>
    change (shift d)^(m:ℤ)=shift ((m:ℤ)*d)
    rw [zpow_natCast,shift_pow]
  | negSucc m =>
    rw [show (Int.negSucc m : ℤ)=-((m+1:ℕ):ℤ) by omega,
      zpow_neg,zpow_natCast,shift_pow,shift_inv,neg_mul]

def translate : Equiv.Perm ℤ := shift 1

theorem ordered_label : translate * reflect * (reflect*translate)⁻¹ = shift 2 := by
  ext t
  change -(((-t)-1))+1=t+2
  omega

theorem ordered_label_nonzero (e : ℤ) (he : e ≠ 0) :
    (translate * reflect * (reflect*translate)⁻¹)^e ≠ 1 := by
  rw [ordered_label,shift_zpow]
  intro eq
  have h := congrArg (fun p : Equiv.Perm ℤ => p 0) eq
  change 0+e*2=0 at h
  omega

open Lean in
run_cmd do
  for d in [``ordered_label,``ordered_label_nonzero] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartLastTwo.AffineLabels
