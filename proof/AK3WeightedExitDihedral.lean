import AK3WeightedExitBoundaryPrefix
import Mathlib.Data.ZMod.Basic

namespace AK3.WeightedExit.Dihedral
open AK3.Class31Orbit (fQuot fPi fNormal fx fy)
open AK3.Class31Entry (f)
open AK3.RestartExit (xY project degree degree_xy basisRun lastBlock ExcludesEndpoints
  project_basis_run project_block image_E3 image_D3 rowsGroup row1_mem row2_mem basis_closure)
open MulOpposite
noncomputable section

abbrev P7 := ZMod 7
abbrev Act7 := (Equiv.Perm P7)ᵐᵒᵖ

def rflc (k : P7) : Equiv.Perm P7 where
  toFun z := -z+k
  invFun z := -z+k
  left_inv z := by change -(-z+k)+k=z; abel
  right_inv z := by change -(-z+k)+k=z; abel

def addC (k : P7) : Equiv.Perm P7 where
  toFun z := z+k
  invFun z := z-k
  left_inv z := by change z+k-k=z; abel
  right_inv z := by change z-k+k=z; abel

def transHom : Multiplicative P7 →* Act7 where
  toFun n := op (addC n.toAdd)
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

def g7 (i : Fin 2) : Act7 := if i=0 then op (rflc 0) else op (addC 1)

def free7 : Verify.F →* Act7 := FreeGroup.lift g7

private theorem free7x : free7 Verify.x=op (rflc 0) := rfl
private theorem free7y : free7 Verify.y=op (addC 1) := rfl

private theorem relation7 :
    (op (addC 1))^(3:ℕ)*op (rflc 0)=op (rflc 0)*(op (addC 1))^(4:ℕ) := by
  apply unop_injective
  decide +kernel

private theorem f_killed : free7 f=1 := by
  rw [AK3.Class31Shear.f_word,map_mul,map_mul,map_mul,map_inv,map_pow,map_pow,map_inv,free7x,free7y]
  calc
    _ = (op (rflc 0))⁻¹*((op (addC 1))^(3:ℕ)*op (rflc 0))*((op (addC 1))⁻¹)^(4:ℕ) := by group
    _ = _ := by rw [relation7]; group

def image : fQuot →* Act7 := QuotientGroup.lift fNormal free7 (by
  apply Subgroup.normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr f_killed))

theorem image_x : image fx=op (rflc 0) := free7x
theorem image_y : image fy=op (addC 1) := free7y

theorem image_y_pow (j : ℤ) : image (fy^j)=op (addC (j : P7)) := by
  rw [map_zpow,image_y]
  change (transHom (Multiplicative.ofAdd (1:P7)))^j = _
  rw [←map_zpow]
  change op (addC (((Multiplicative.ofAdd (1:P7))^j).toAdd))=_
  change op (addC (j • (1:P7)))=_
  simp only [zsmul_one]

theorem image_xy (k : ℤ) : image (xY k)=op (rflc (k : P7)) := by
  unfold xY
  rw [map_mul,image_x,image_y_pow]
  apply unop_injective
  ext z
  change -z+0+(k:P7)=-z+(k:P7)
  rw [add_zero]

theorem image_xy_square (k : ℤ) : (image (xY k))^2=1 := by
  rw [image_xy,pow_two]
  apply unop_injective
  ext z
  change -(-z+(k:P7))+(k:P7)=z
  abel

theorem image_xy_even (k e : ℤ) (he : e%2=0) : image ((xY k)^e)=1 := by
  rw [map_zpow, show e=2*(e/2) by omega,zpow_mul]
  change ((image (xY k))^(2:ℤ))^(e/2)=1
  rw [show (2:ℤ)=(2:ℕ) by rfl,zpow_natCast,image_xy_square,one_zpow]

private theorem degree_power (k e : ℤ) : (degree ((xY k)^e)).toAdd=e := by
  rw [map_zpow,degree_xy]
  change e • (1:ℤ)=e
  simp only [zsmul_one,Int.cast_id]

private theorem degree_conj (d w : fQuot) : degree (d*w*d⁻¹)=degree w := by
  rw [map_mul,map_mul,map_inv,mul_comm (degree d) (degree w),mul_assoc,mul_inv_cancel,mul_one]

def EvenNontrivialImage (w : fQuot) : Prop :=
    (degree w).toAdd % 2=0 ∧ image w≠1

private theorem even_conj {w : fQuot} (h : EvenNontrivialImage w) (d : fQuot) :
    EvenNontrivialImage (d*w*d⁻¹) := by
  refine ⟨by rw [degree_conj]; exact h.1,?_⟩
  rw [map_mul,map_mul,map_inv]
  intro e
  apply h.2
  calc
    image w = (image d)⁻¹*(image d*image w*(image d)⁻¹)*image d := by group
    _ = 1 := by rw [e]; group

/-- Even x-height plus nontrivial dihedral image is a separate obstruction;
it does not require fixed points in the weighted action. -/
theorem even_before_last_xy (p : fQuot×fQuot)
    (h : EvenNontrivialImage p.1 ∨ EvenNontrivialImage p.2)
    (a b : fQuot) (ns : List AK3.RestartHistory.Move) (k : ℤ) :
    basisRun ns (lastBlock p a b)≠(1,xY k) := by
  intro hit
  have impossible (w : fQuot) (hw : EvenNontrivialImage w)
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
    exact hw.2 (image_xy_even k e (by simpa only [degree_power] using hw.1))
  rcases h with h|h
  · exact impossible _ (even_conj h a) (row1_mem (lastBlock p a b))
  · exact impossible _ (even_conj h b) (row2_mem (lastBlock p a b))

end
open Lean in
run_cmd do
  for d in [``image,``image_y_pow,``image_xy,``image_xy_even,``even_before_last_xy] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.Dihedral
