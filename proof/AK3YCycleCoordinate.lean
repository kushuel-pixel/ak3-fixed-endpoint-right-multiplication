import AK3YSeamRoutes
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace AK3.YCycle

def unitShift (N d : ℕ) (h : d.Coprime N) : ZMod N ≃ ZMod N where
  toFun z := z * ↑((ZMod.unitOfCoprime d h)⁻¹)
  invFun z := z * ↑(ZMod.unitOfCoprime d h)
  left_inv z := by simp only [mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
  right_inv z := by simp only [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]

theorem unitShift_add (N d : ℕ) (h : d.Coprime N) (z : ZMod N) :
    unitShift N d h (z+d)=unitShift N d h z + 1 := by
  change (z+(d:ZMod N))*↑((ZMod.unitOfCoprime d h)⁻¹) = _
  rw [add_mul, ← ZMod.coe_unitOfCoprime d h]
  simp only [unitShift,Equiv.coe_fn_mk,← Units.val_mul,mul_inv_cancel,Units.val_one]

def longShift (N d : ℕ) [NeZero N] [NeZero d] [NeZero (N*d)] :
    ZMod (N*d) ≃ Fin d × ZMod N :=
  (ZMod.finEquiv (N*d)).toEquiv.symm.trans
    ((finProdFinEquiv (m:=N) (n:=d)).symm.trans
      ((Equiv.prodComm _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv N).toEquiv)))

private theorem val_fin (N : ℕ) [NeZero N] (z : ZMod N) :
    ((ZMod.finEquiv N).symm z).val = z.val := by
  cases N with
  | zero => exact False.elim ((NeZero.ne 0) rfl)
  | succ n => rfl

private theorem fin_cast (N : ℕ) [NeZero N] (z : Fin N) :
    ZMod.finEquiv N z = (z.val:ZMod N) := by
  have h := val_fin N (ZMod.finEquiv N z)
  rw [RingEquiv.symm_apply_apply] at h
  rw [h,ZMod.natCast_zmod_val]

theorem longShift_form (N d : ℕ) [NeZero N] [NeZero d] [NeZero (N*d)]
    (a : Fin d) (z : ZMod N) :
    (longShift N d).symm (a,z) = ((a.val+d*z.val : ℕ) : ZMod (N*d)) := by
  change ZMod.finEquiv (N*d)
    (finProdFinEquiv ((ZMod.finEquiv N).symm z,a)) = _
  rw [fin_cast]
  change ((a.val+d*((ZMod.finEquiv N).symm z).val:ℕ):ZMod (N*d)) = _
  rw [val_fin]

theorem longShift_symm_add (N d : ℕ) [NeZero N] [NeZero d] [NeZero (N*d)]
    (a : Fin d) (z : ZMod N) :
    (longShift N d).symm (a,z+1) = (longShift N d).symm (a,z) + d := by
  rw [longShift_form,longShift_form,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod]
  have decomp : (z.val+1)%N + N*((z.val+1)/N)=z.val+1 := by
    simpa only [Nat.mul_comm] using Nat.mod_add_div (z.val+1) N
  have zm : (d:ZMod (N*d))*(N:ZMod (N*d))=0 := by
    rw [mul_comm,←Nat.cast_mul,ZMod.natCast_self]
  have h := congrArg (fun t : ℕ => (d:ZMod (N*d)) * (t:ZMod (N*d))) decomp
  push_cast at h ⊢
  rw [mul_add,←mul_assoc,zm,zero_mul,add_zero,mul_add,mul_one] at h
  rw [h]
  ring

theorem longShift_add (N d : ℕ) [NeZero N] [NeZero d] [NeZero (N*d)] (z : ZMod (N*d)) :
    longShift N d (z+d) = ((longShift N d z).1,(longShift N d z).2+1) := by
  apply (longShift N d).symm.injective
  rw [Equiv.symm_apply_apply,longShift_symm_add,Prod.mk.eta,Equiv.symm_apply_apply]

open Lean in
run_cmd do
  for d in [``unitShift_add,``longShift_add] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YCycle
