import AK3YCycleGlobal

namespace AK3.YCycle
open AK3.Class31Orbit (fQuot fNormal fPi fx fy)
open AK3.Class31Entry (f)
open AK3.WeightedExit (r r_word)
open MulOpposite

abbrev State := Point × ℤ
abbrev Action := (Equiv.Perm State)ᵐᵒᵖ

def portId (p : Point) : ℕ × ℕ × ℕ := (p.1,p.2.1,p.2.2.1)

def weight (p : Point) : ℤ := if portId (encode3 p)=(0,0,1) then 2 else 1

theorem weight_pos (p : Point) : 0<weight p := by
  unfold weight
  split <;> decide

theorem weight_shift (p : Point) : weight (pointAdd p 3)=weight p := by
  unfold weight
  rw [encode3_add]
  rfl

def Xlift : Equiv.Perm State where
  toFun w := (xp w.1,w.2+weight w.1)
  invFun w := (xp.symm w.1,w.2-weight (xp.symm w.1))
  left_inv w := by simp
  right_inv w := by simp

def Ylift : Equiv.Perm State :=
  Equiv.prodCongr yp (Equiv.refl ℤ)

def run (g : Action) (p : State) : State := unop g p

theorem run_mul (g h : Action) (p : State) : run (g*h) p=run h (run g p) := rfl

theorem run_one (p : State) : run 1 p=p := rfl

theorem run_inv_cancel (g : Action) (p : State) : run g⁻¹ (run g p)=p := by
  rw [←run_mul,mul_inv_cancel,run_one]

theorem ylift_power (n : ℕ) (p : Point) (t : ℤ) :
    (Ylift^n) (p,t)=((yp^n) p,t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    rfl

theorem lifted_relation : (op Ylift)^(3:ℕ)*op Xlift=op Xlift*(op Ylift)^(4:ℕ) := by
  apply unop_injective
  apply Equiv.ext
  intro p
  rcases p with ⟨p,t⟩
  change Xlift ((Ylift^3) (p,t)) = (Ylift^4) (xp p,t+weight p)
  rw [ylift_power,ylift_power]
  change (xp ((yp^3) p),t+weight ((yp^3) p))=((yp^4) (xp p),t+weight p)
  rw [xp_yp_relation,yp_power p 3,weight_shift]

def gen (i : Fin 2) : Action := if i=0 then op Xlift else op Ylift
def freeAction : Verify.F →* Action := FreeGroup.lift gen

theorem free_x : freeAction Verify.x=op Xlift := rfl
theorem free_y : freeAction Verify.y=op Ylift := rfl

theorem kills_f : freeAction f=1 := by
  rw [AK3.Class31Shear.f_word,map_mul,map_mul,map_mul,map_inv,map_pow,map_pow,map_inv,free_x,free_y]
  calc
    _ = (op Xlift)⁻¹*((op Ylift)^(3:ℕ)*op Xlift)*((op Ylift)⁻¹)^(4:ℕ) := by group
    _ = _ := by rw [lifted_relation]; group

private theorem kills_normal : fNormal ≤ freeAction.ker := by
  apply Subgroup.normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr kills_f)

def action : fQuot →* Action := QuotientGroup.lift fNormal freeAction kills_normal

theorem action_x : action fx=op Xlift := free_x
theorem action_y : action fy=op Ylift := free_y

def a0 : Point := ⟨0,1,0,0⟩
def a1 : Point := ⟨0,1,0,1⟩
def b0 : Point := ⟨0,0,0,0⟩
def c0 : Point := ⟨1,0,0,0⟩
def c3 : Point := ⟨1,0,0,3⟩
def base : State := (a0,0)

theorem exact_pins :
    Xlift (a0,0)=(b0,1) ∧ Xlift (b0,1)=(c0,2) ∧
      Xlift (a1,0)=(c3,2) ∧ (yp⁻¹^5) c0=c3 ∧ (yp^5) a1=a0 := by
  decide +kernel

theorem y3_fixes : run (action (fy^(3:ℕ))) base=base := by
  rw [map_pow,action_y]
  decide +kernel

theorem r_fixes : run (action r) base=base := by
  rw [r_word,map_mul,map_mul,map_mul,map_mul,map_inv,map_zpow,map_zpow,action_x,action_y]
  decide +kernel

open Lean in
run_cmd do
  for d in [``weight_pos,``lifted_relation,``kills_f,``exact_pins,``y3_fixes,``r_fixes] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.YCycle
