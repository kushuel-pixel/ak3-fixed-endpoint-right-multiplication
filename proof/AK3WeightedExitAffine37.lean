import AK3WeightedExitDihedral

namespace AK3.WeightedExit.Affine37
open AK3.Class31Orbit (fQuot fPi fNormal fx fy)
open AK3.Class31Entry (f)
open AK3.RestartExit (xY degree degree_xy basisRun lastBlock rowsGroup row1_mem row2_mem basis_closure)
open MulOpposite
noncomputable section

abbrev P37 := ZMod 37
abbrev Act37 := (Equiv.Perm P37)ᵐᵒᵖ

def affine (k : P37) : Equiv.Perm P37 where
  toFun z := 26*z+k
  invFun z := 10*(z-k)
  left_inv z := by
    change 10*(26*z+k-k)=z
    rw [add_sub_cancel_right,←mul_assoc,show (10*26:P37)=1 by decide +kernel,one_mul]
  right_inv z := by
    change 26*(10*(z-k))+k=z
    rw [←mul_assoc,show (26*10:P37)=1 by decide +kernel,one_mul,sub_add_cancel]

def translation (k : P37) : Equiv.Perm P37 where
  toFun z := z+k
  invFun z := z-k
  left_inv z := by change z+k-k=z; abel
  right_inv z := by change z-k+k=z; abel

def transHom : Multiplicative P37 →* Act37 where
  toFun n := op (translation n.toAdd)
  map_one' := by
    apply unop_injective
    ext z
    change z+0=z
    exact add_zero _
  map_mul' m n := by
    apply unop_injective
    ext z
    change z+(m.toAdd+n.toAdd)=z+m.toAdd+n.toAdd
    exact (add_assoc ..).symm

def gen (i : Fin 2) : Act37 := if i=0 then op (affine 0) else op (translation 1)

def free : Verify.F →* Act37 := FreeGroup.lift gen

private theorem free_x : free Verify.x=op (affine 0) := rfl
private theorem free_y : free Verify.y=op (translation 1) := rfl

private theorem relation :
    (op (translation 1))^(3:ℕ)*op (affine 0)=op (affine 0)*(op (translation 1))^(4:ℕ) := by
  apply unop_injective
  decide +kernel

private theorem f_killed : free f=1 := by
  rw [AK3.Class31Shear.f_word,map_mul,map_mul,map_mul,map_inv,map_pow,map_pow,map_inv,free_x,free_y]
  calc
    _ = (op (affine 0))⁻¹*((op (translation 1))^(3:ℕ)*op (affine 0))*((op (translation 1))⁻¹)^(4:ℕ) := by group
    _ = _ := by rw [relation]; group

def image : fQuot →* Act37 := QuotientGroup.lift fNormal free (by
  apply Subgroup.normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr f_killed))

theorem image_x : image fx=op (affine 0) := free_x
theorem image_y : image fy=op (translation 1) := free_y

theorem image_y_pow (j : ℤ) : image (fy^j)=op (translation (j:P37)) := by
  rw [map_zpow,image_y]
  change (transHom (Multiplicative.ofAdd (1:P37)))^j = _
  rw [←map_zpow]
  change op (translation (j • (1:P37)))=_
  simp only [zsmul_one]

theorem image_xy (k : ℤ) : image (xY k)=op (affine (k:P37)) := by
  unfold xY
  rw [map_mul,image_x,image_y_pow]
  apply unop_injective
  ext z
  change 26*z+0+(k:P37)=26*z+(k:P37)
  rw [add_zero]

theorem image_xy_cube (k : ℤ) : (image (xY k))^3=1 := by
  rw [image_xy,pow_succ,pow_two]
  apply unop_injective
  ext z
  change 26*(26*(26*z+(k:P37))+(k:P37))+(k:P37)=z
  calc
    _ = (26*26*26)*z+(26*26+26+1)*(k:P37) := by ring
    _ = _ := by
      rw [show (26*26*26:P37)=1 by decide +kernel,show (26*26+26+1:P37)=0 by decide +kernel,
        one_mul,zero_mul,add_zero]

theorem image_xy_multiple (k e : ℤ) (he : e%3=0) : image ((xY k)^e)=1 := by
  rw [map_zpow, show e=3*(e/3) by omega,zpow_mul]
  change ((image (xY k))^(3:ℤ))^(e/3)=1
  rw [show (3:ℤ)=(3:ℕ) by rfl,zpow_natCast,image_xy_cube,one_zpow]

private theorem degree_power (k e : ℤ) : (degree ((xY k)^e)).toAdd=e := by
  rw [map_zpow,degree_xy]
  change e • (1:ℤ)=e
  simp only [zsmul_one,Int.cast_id]

private theorem degree_conj (d w : fQuot) : degree (d*w*d⁻¹)=degree w := by
  rw [map_mul,map_mul,map_inv,mul_comm (degree d) (degree w),mul_assoc,mul_inv_cancel,mul_one]

def MultipleNontrivialImage (w : fQuot) : Prop :=
    (degree w).toAdd % 3=0 ∧ image w≠1

private theorem multiple_conj {w : fQuot} (h : MultipleNontrivialImage w) (d : fQuot) :
    MultipleNontrivialImage (d*w*d⁻¹) := by
  refine ⟨by rw [degree_conj]; exact h.1,?_⟩
  rw [map_mul,map_mul,map_inv]
  intro e
  apply h.2
  calc
    image w = (image d)⁻¹*(image d*image w*(image d)⁻¹)*image d := by group
    _ = 1 := by rw [e]; group

theorem multiple_before_last_xy (p : fQuot×fQuot)
    (h : MultipleNontrivialImage p.1 ∨ MultipleNontrivialImage p.2)
    (a b : fQuot) (ns : List AK3.RestartHistory.Move) (k : ℤ) :
    basisRun ns (lastBlock p a b)≠(1,xY k) := by
  intro hit
  have impossible (w : fQuot) (hw : MultipleNontrivialImage w)
      (mem : w∈rowsGroup (lastBlock p a b)) : False := by
    rw [←basis_closure ns (lastBlock p a b),hit] at mem
    have sub : rowsGroup ((1:fQuot),xY k) ≤ Subgroup.closure {xY k} := by
      apply (Subgroup.closure_le _).2
      intro t ht
      rcases (show t=1 ∨ t=xY k by
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ht) with h1|h2
      · rw [h1]; exact (Subgroup.closure ({xY k}:Set fQuot)).one_mem
      · rw [h2]; exact Subgroup.mem_closure_singleton_self (xY k)
    obtain ⟨e,rfl⟩ := Subgroup.mem_closure_singleton.mp (sub mem)
    exact hw.2 (image_xy_multiple k e (by simpa only [degree_power] using hw.1))
  rcases h with h|h
  · exact impossible _ (multiple_conj h a) (row1_mem (lastBlock p a b))
  · exact impossible _ (multiple_conj h b) (row2_mem (lastBlock p a b))

end
open Lean in
run_cmd do
  for d in [``image,``image_y_pow,``image_xy_cube,``image_xy_multiple,``multiple_before_last_xy] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.Affine37
