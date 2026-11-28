import AK3TerminalAffineArith

namespace AK3.Terminal.Affine
open AK3.Class31Orbit (fQuot fPi fNormal fx fy)
open AK3.Class31Entry (f)
open AK3.RestartExit (xY)
open MulOpposite
noncomputable section

structure Model (R : Type*) [CommRing R] where
  slope : R
  invSlope : R
  invertible : slope*invSlope=1
  relation : slope*3=4

variable {R : Type*} [CommRing R]
abbrev Act (R : Type*) := (Equiv.Perm R)ᵐᵒᵖ

def Model.scale (M : Model R) : Equiv.Perm R where
  toFun z := M.slope*z
  invFun z := M.invSlope*z
  left_inv z := by
    change M.invSlope*(M.slope*z)=z
    rw [←mul_assoc,mul_comm M.invSlope,M.invertible,one_mul]
  right_inv z := by
    change M.slope*(M.invSlope*z)=z
    rw [←mul_assoc,M.invertible,one_mul]

def translation (a : R) : Equiv.Perm R where
  toFun z := z+a
  invFun z := z-a
  left_inv z := by change z+a-a=z; abel
  right_inv z := by change z-a+a=z; abel

def transHom : Multiplicative R →* Act R where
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

def Model.gen (M : Model R) (i : Fin 2) : Act R :=
  if i=0 then op M.scale else op (translation 1)

def Model.free (M : Model R) : Verify.F →* Act R := FreeGroup.lift M.gen

theorem Model.free_x (M : Model R) : M.free Verify.x=op M.scale := rfl
theorem Model.free_y (M : Model R) : M.free Verify.y=op (translation 1) := rfl

theorem translate_pow (n : ℕ) : (op (translation (1:R)))^n=op (translation (n:R)) := by
  change (transHom (Multiplicative.ofAdd (1:R)))^n = _
  rw [←map_pow]
  change op (translation (n • (1:R)))=_
  simp only [nsmul_one]

theorem Model.action_relation (M : Model R) :
    (op (translation (1:R)))^(3:ℕ)*op M.scale=op M.scale*(op (translation 1))^(4:ℕ) := by
  rw [translate_pow,translate_pow]
  apply unop_injective
  ext z
  change M.slope*(z+(3:ℕ))=M.slope*z+(4:ℕ)
  norm_num
  rw [mul_add,M.relation]

theorem Model.f_killed (M : Model R) : M.free f=1 := by
  rw [AK3.Class31Shear.f_word,map_mul,map_mul,map_mul,map_inv,map_pow,map_pow,map_inv,Model.free_x,Model.free_y]
  calc
    _ = (op M.scale)⁻¹*((op (translation (1:R)))^(3:ℕ)*op M.scale)*((op (translation (1:R)))⁻¹)^(4:ℕ) := by group
    _ = _ := by rw [M.action_relation]; group

def Model.image (M : Model R) : fQuot →* Act R := QuotientGroup.lift fNormal M.free (by
  apply Subgroup.normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr M.f_killed))

theorem Model.image_x (M : Model R) : M.image fx=op M.scale := M.free_x
theorem Model.image_y (M : Model R) : M.image fy=op (translation 1) := M.free_y

theorem Model.image_y_pow (M : Model R) (j : ℤ) : M.image (fy^j)=op (translation (j:R)) := by
  rw [map_zpow,M.image_y]
  change (transHom (Multiplicative.ofAdd (1:R)))^j = _
  rw [←map_zpow]
  change op (translation (j • (1:R)))=_
  simp only [zsmul_one]

def run {S : Type*} (g : Act S) (p : S) : S := unop g p
theorem run_mul {S : Type*} (a b : Act S) (p : S) : run (a*b) p=run b (run a p) := rfl
theorem run_one {S : Type*} (p : S) : run (1:Act S) p=p := rfl

theorem Model.x_pow_action (M : Model R) (n : ℕ) (z : R) :
    run (M.image (fx^n)) z=M.slope^n*z := by
  induction n with
  | zero => rw [pow_zero,map_one,run_one,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ,M.image.map_mul,run_mul,ih,M.image_x]
    change M.slope*(M.slope^n*z)=M.slope^(n+1)*z
    rw [pow_succ',mul_assoc]

theorem Model.xy_action (M : Model R) (a : ℤ) (z : R) :
    run (M.image (xY a)) z=M.slope*z+(a:R) := by
  unfold xY
  rw [map_mul,run_mul,M.image_x,M.image_y_pow]
  rfl

def Model.intercept (M : Model R) : List ℤ → R
  | [] => 0
  | a::t => M.slope^t.length*(a:R)+M.intercept t

theorem Model.word_action (M : Model R) (w : List ℤ) (z : R) :
    run (M.image (word w)) z=M.slope^w.length*z+M.intercept w := by
  induction w generalizing z with
  | nil => simp [word,run_one,Model.intercept]
  | cons a t ih =>
    rw [word,map_mul,run_mul,M.xy_action,ih]
    simp only [List.length_cons,Model.intercept,pow_succ]
    ring

theorem Model.cleared (M : Model R) (w : List ℤ) :
    (3:R)^w.length*M.intercept w=3*(sum w:R) := by
  have h (n : ℕ) : (3:R)^n*M.slope^n=4^n := by
    rw [←mul_pow,mul_comm,M.relation]
  induction w with
  | nil => simp [sum,Model.intercept]
  | cons a t ih =>
    simp only [List.length_cons,Model.intercept,sum,pow_succ,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat]
    calc
      _ = 3*(((3:R)^t.length*M.slope^t.length)*(a:R))+3*((3:R)^t.length*M.intercept t) := by ring
      _ = _ := by rw [h,ih]; ring

end
open Lean in
run_cmd do
  for d in [``Model.action_relation,``Model.f_killed,``Model.x_pow_action,``Model.word_action,``Model.cleared] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Affine
