import AK3SSevenQf
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic

namespace AK3.SSeven.Relative
open Monoid.Coprod
noncomputable section

abbrev C5 := Multiplicative (ZMod 5)
abbrev Stable := Multiplicative ℤ
abbrev Coeff := Monoid.Coprod C5 C5
def Ambient := Monoid.Coprod Coeff Stable
instance : Group Ambient := inferInstanceAs (Group (Monoid.Coprod Coeff Stable))

def coeffIn : Coeff →* Ambient :=
  { toFun := fun a => (inl a : Monoid.Coprod Coeff Stable)
    map_one' := (inl : Coeff →* Monoid.Coprod Coeff Stable).map_one
    map_mul' := (inl : Coeff →* Monoid.Coprod Coeff Stable).map_mul }

def stableIn : Stable →* Ambient :=
  { toFun := fun a => (inr a : Monoid.Coprod Coeff Stable)
    map_one' := (inr : Stable →* Monoid.Coprod Coeff Stable).map_one
    map_mul' := (inr : Stable →* Monoid.Coprod Coeff Stable).map_mul }

def torsionGen : C5 := Multiplicative.ofAdd (1 : ZMod 5)
def stableGen : Stable := Multiplicative.ofAdd (1 : ℤ)
def coeffY : Coeff := inl torsionGen
def coeffV : Coeff := inr torsionGen
def yA : Ambient := coeffIn coeffY
def vA : Ambient := coeffIn coeffV
def tA : Ambient := stableIn stableGen
def uA : Ambient := tA*vA*tA⁻¹

theorem torsionGen5 : torsionGen^5=1 := by decide +kernel
theorem coeffY_ne : coeffY ≠ 1 := by
  intro h
  have q : (inl torsionGen : Coeff) = inl 1 := h.trans (MonoidHom.map_one inl).symm
  have v := inl_injective q
  exact (by decide : torsionGen ≠ 1) v

theorem yA5 : yA^5=1 := by
  simp only [yA,coeffY,←map_pow,torsionGen5,map_one]

theorem vA5 : vA^5=1 := by
  simp only [vA,coeffV,←map_pow,torsionGen5,map_one]

theorem uA5 : uA^5=1 := by
  have h (n : Nat) : uA^n=tA*vA^n*tA⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,pow_succ,uA]; group
  rw [h,vA5]
  group

def rel (i : Sheet) : Ambient := evaluate yA uA (relator i)
def relSet : Set Ambient := Set.range rel
def relNorm : Subgroup Ambient := Subgroup.normalClosure relSet
instance relNormNormal : relNorm.Normal := by unfold relNorm; infer_instance
abbrev RelativeQ := Ambient ⧸ relNorm
def qmap : Ambient →* RelativeQ := QuotientGroup.mk' relNorm

theorem qmap_rel (i : Sheet) : qmap (rel i)=1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)

def intoRelativeFree : Verify.F →* RelativeQ :=
  FreeGroup.lift (fun i : Fin 2 => if i=0 then qmap yA else qmap uA)

@[simp] theorem intoRelative_x : intoRelativeFree Verify.x=qmap yA := rfl
@[simp] theorem intoRelative_y : intoRelativeFree Verify.y=qmap uA := rfl

theorem intoRelativeFree_kills : qfNorm ≤ intoRelativeFree.ker := by
  apply Subgroup.normalClosure_le_normal
  intro g h
  change intoRelativeFree g=1
  rcases h with rfl|rfl|⟨i,rfl⟩
  · simp [← map_pow (f := qmap),yA5]
  · simp [← map_pow (f := qmap),uA5]
  · rw [map_evaluate,intoRelative_x,intoRelative_y,←map_evaluate qmap]
    exact qmap_rel i

def intoRelative : Qf →* RelativeQ := QuotientGroup.lift qfNorm intoRelativeFree intoRelativeFree_kills

theorem intoRelative_yQ : intoRelative yQ = qmap yA := rfl

/-- A collapse of the exact old generator supplies an explicit nontrivial
coefficient in the kernel of the relative presentation map. No van Kampen
or Howie existence assumption is part of this statement. -/
theorem collapse_relative_kernel (h : yQ=1) : coeffY≠1 ∧ yA ∈ relNorm := by
  refine ⟨coeffY_ne, (QuotientGroup.eq_one_iff _).mp ?_⟩
  change qmap yA = 1
  rw [←intoRelative_yQ,h,map_one]

#print axioms collapse_relative_kernel
end
end AK3.SSeven.Relative
