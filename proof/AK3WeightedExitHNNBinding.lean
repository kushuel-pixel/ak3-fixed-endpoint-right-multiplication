import AK3WeightedExitHNNGrowth
import AK3WeightedExitBrittonSpelling

namespace AK3.WeightedExit.HNNBinding
open AK3.Class31Orbit (fQuot fPi fNormal fx fy)
open AK3.Class31Entry (f)
open Multiplicative
noncomputable section

abbrev Base := Multiplicative ℤ

def times (m : ℤ) : Base →* Base where
  toFun a := ofAdd (m*a.toAdd)
  map_one' := by change ofAdd (m*0)=ofAdd 0; rw [mul_zero]
  map_mul' a b := by
    change ofAdd (m*(a.toAdd+b.toAdd))=ofAdd (m*a.toAdd+m*b.toAdd)
    rw [mul_add]

private theorem times_inj {m : ℤ} (hm : m≠0) : Function.Injective (times m) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  exact (mul_left_cancel₀ hm (congrArg Multiplicative.toAdd h))

abbrev A4 : Subgroup Base := (times 4).range
abbrev B3 : Subgroup Base := (times 3).range

def phi : A4 ≃* B3 :=
  (MonoidHom.ofInjective (times_inj (m:=4) (by decide))).symm.trans
    (MonoidHom.ofInjective (times_inj (m:=3) (by decide)))

abbrev Target := HNNExtension Base A4 B3 phi

def xx : Target := HNNExtension.t
def yy : Target := HNNExtension.of (ofAdd (1:ℤ))

private theorem relation : yy^(3:ℕ)*xx=xx*yy^(4:ℕ) := by
  let a : A4 := ⟨times 4 (ofAdd (1:ℤ)),⟨ofAdd 1,rfl⟩⟩
  have h : xx*HNNExtension.of (a:Base)=HNNExtension.of (phi a:Base)*xx :=
    HNNExtension.t_mul_of a
  have eq4 : HNNExtension.of (a:Base)=(yy^(4:ℕ)) := by
    unfold yy
    rw [←map_pow]
    rfl
  have eq3 : HNNExtension.of (phi a:Base)=yy^(3:ℕ) := by
    unfold yy
    rw [←map_pow]
    have ea : (MonoidHom.ofInjective (times_inj (m:=4) (by decide))) (ofAdd (1:ℤ))=a := rfl
    have eb : ((MonoidHom.ofInjective (times_inj (m:=4) (by decide))).symm a : Base)=ofAdd 1 :=
      (MulEquiv.symm_apply_eq _).mpr ea
    change HNNExtension.of (times 3 ((MonoidHom.ofInjective (times_inj (m:=4) (by decide))).symm a))=_
    rw [eb]
    rfl
  rw [eq4,eq3] at h
  exact h.symm

def free : Verify.F →* Target := FreeGroup.lift (fun i : Fin 2 => if i=0 then xx else yy)
private theorem free_x : free Verify.x=xx := rfl
private theorem free_y : free Verify.y=yy := rfl

private theorem kills : free f=1 := by
  rw [AK3.Class31Shear.f_word,map_mul,map_mul,map_mul,map_inv,map_pow,map_pow,map_inv,free_x,free_y]
  calc
    _ = xx⁻¹*(yy^(3:ℕ)*xx)*(yy⁻¹)^(4:ℕ) := by group
    _ = _ := by rw [relation]; group

def quotient : fQuot →* Target :=
  QuotientGroup.lift fNormal free (by
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr kills))

theorem quotient_x : quotient fx=xx := free_x
theorem quotient_y : quotient fy=yy := free_y

theorem quotient_y_pow (e : ℤ) : quotient (fy^e)=HNNExtension.of (ofAdd e) := by
  rw [map_zpow,quotient_y]
  unfold yy
  rw [←map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  change e • (1:ℤ)=e
  simp only [zsmul_one,Int.cast_id]

theorem mem4 (e : ℤ) : ofAdd e ∈ A4 ↔ e%4=0 := by
  constructor
  · rintro ⟨a,ha⟩
    have h : 4*a.toAdd=e := congrArg Multiplicative.toAdd ha
    omega
  · intro h
    exact ⟨ofAdd (e/4),congrArg ofAdd (by omega : 4*(e/4)=e)⟩

theorem mem3 (e : ℤ) : ofAdd e ∈ B3 ↔ e%3=0 := by
  constructor
  · rintro ⟨a,ha⟩
    have h : 3*a.toAdd=e := congrArg Multiplicative.toAdd ha
    omega
  · intro h
    exact ⟨ofAdd (e/3),congrArg ofAdd (by omega : 3*(e/3)=e)⟩

end
open Lean in
run_cmd do
  for d in [``quotient,``quotient_x,``quotient_y_pow,``mem4,``mem3] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.WeightedExit.HNNBinding
