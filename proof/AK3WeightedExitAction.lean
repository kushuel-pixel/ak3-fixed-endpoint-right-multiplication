import AK3RestartExitEndpoints

namespace AK3.WeightedExit
open AK3.Class31Orbit (fQuot fNormal fPi fx fy)
open AK3.Class31Entry (f)
open Verify.AtomicSemantics
open MulOpposite

abbrev Point := ℤ × ℤ
abbrev State := Point × ℤ
abbrev Action := (Equiv.Perm State)ᵐᵒᵖ

private def enc3 : Point ≃ Point where
  toFun w := (3*w.1+w.2%3,w.2/3)
  invFun w := (w.1/3,3*w.2+w.1%3)
  left_inv w := by rcases w with ⟨a,b⟩; apply Prod.ext <;> dsimp <;> omega
  right_inv w := by rcases w with ⟨a,b⟩; apply Prod.ext <;> dsimp <;> omega

private def enc4 : Point ≃ Point where
  toFun w := (4*w.1+w.2%4,w.2/4)
  invFun w := (w.1/4,4*w.2+w.1%4)
  left_inv w := by rcases w with ⟨a,b⟩; apply Prod.ext <;> dsimp <;> omega
  right_inv w := by rcases w with ⟨a,b⟩; apply Prod.ext <;> dsimp <;> omega

private def rotate : Point ≃ Point := Equiv.prodCongr (Equiv.swap 1 3) (Equiv.refl ℤ)

def xp : Equiv.Perm Point := enc3.trans (rotate.trans enc4.symm)

def weight (w : Point) : ℤ := 1 + if (enc3 w).1=1 then 1 else 0

theorem weight_pos (w : Point) : 0<weight w := by
  unfold weight
  split <;> decide

private theorem weight_shift (a b : ℤ) : weight (a,b+3)=weight (a,b) := by
  unfold weight
  change 1+(if 3*a+(b+3)%3=1 then 1 else 0) = 1+(if 3*a+b%3=1 then 1 else 0)
  rw [show (b+3)%3=b%3 by omega]

theorem xp_shift (a b : ℤ) : xp (a,b+3)=((xp (a,b)).1,(xp (a,b)).2+4) := by
  let π := Equiv.swap (1:ℤ) 3
  change (π (3*a+(b+3)%3)/4,4*((b+3)/3)+π (3*a+(b+3)%3)%4) =
    (π (3*a+b%3)/4,4*(b/3)+π (3*a+b%3)%4+4)
  rw [show (b+3)%3=b%3 by omega,show (b+3)/3=b/3+1 by omega]
  apply Prod.ext
  · rfl
  · dsimp
    omega

def Xlift : Equiv.Perm State where
  toFun w := (xp w.1,w.2+weight w.1)
  invFun w := (xp.symm w.1,w.2-weight (xp.symm w.1))
  left_inv w := by simp
  right_inv w := by simp

def Ylift : Equiv.Perm State where
  toFun w := ((w.1.1,w.1.2+1),w.2)
  invFun w := ((w.1.1,w.1.2-1),w.2)
  left_inv w := by rcases w with ⟨⟨a,b⟩,c⟩; apply Prod.ext <;> simp
  right_inv w := by rcases w with ⟨⟨a,b⟩,c⟩; apply Prod.ext <;> simp

def run (g : Action) (p : State) : State := unop g p

theorem run_mul (g h : Action) (p : State) : run (g*h) p=run h (run g p) := rfl

theorem run_one (p : State) : run 1 p=p := rfl

theorem run_inv_cancel (g : Action) (p : State) : run g⁻¹ (run g p)=p := by
  rw [←run_mul,mul_inv_cancel,run_one]

private theorem y_three (p : State) : (Ylift^(3:ℕ)) p=((p.1.1,p.1.2+3),p.2) := by
  rcases p with ⟨⟨a,b⟩,c⟩
  change ((a,((b+1)+1)+1),c)=((a,b+3),c)
  have h : ((b+1)+1)+1=b+3 := by omega
  rw [h]

private theorem y_four (p : State) : (Ylift^(4:ℕ)) p=((p.1.1,p.1.2+4),p.2) := by
  rcases p with ⟨⟨a,b⟩,c⟩
  change ((a,(((b+1)+1)+1)+1),c)=((a,b+4),c)
  have h : (((b+1)+1)+1)+1=b+4 := by omega
  rw [h]

theorem lifted_relation : (op Ylift)^(3:ℕ)*op Xlift=op Xlift*(op Ylift)^(4:ℕ) := by
  apply unop_injective
  apply Equiv.ext
  intro p
  rcases p with ⟨⟨a,b⟩,c⟩
  change Xlift ((Ylift^(3:ℕ)) ((a,b),c)) = (Ylift^(4:ℕ)) (Xlift ((a,b),c))
  rw [y_three,y_four]
  change (xp (a,b+3),c+weight (a,b+3)) =
    (((xp (a,b)).1,(xp (a,b)).2+4),c+weight (a,b))
  rw [xp_shift,weight_shift]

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

def quotientAction : fQuot →* Action := QuotientGroup.lift fNormal freeAction kills_normal

theorem lift_exact (w : Verify.F) : quotientAction (fPi w)=freeAction w := rfl
theorem quotient_x : quotientAction fx=op Xlift := free_x
theorem quotient_y : quotientAction fy=op Ylift := free_y

def base : Point := (0,0)
def base0 : State := (base,0)

theorem x_step : run (quotientAction fx) base0=(base,1) := by
  rw [quotient_x]
  decide +kernel

theorem y_step : run (quotientAction fy) base0=((0,1),0) := by
  rw [quotient_y]
  decide +kernel

theorem seeds_fix :
    run (freeAction (evalState AK3.Class31Route.S).1) base0=base0 ∧
    run (freeAction (evalState AK3.Class31Route.S).2) base0=base0 := by
  constructor
  · change run (freeAction f) base0=base0
    rw [kills_f,run_one]
  · have e : (evalState AK3.Class31Route.S).2 =
      Verify.x*Verify.x*Verify.y^(-5:ℤ)*Verify.x⁻¹*Verify.y^(5:ℤ) := by decide +kernel
    rw [e]
    simp only [map_mul,map_inv,map_zpow,free_x,free_y]
    decide +kernel

end AK3.WeightedExit
open Lean in
run_cmd do
  for d in [``AK3.WeightedExit.weight_pos,``AK3.WeightedExit.xp_shift,
    ``AK3.WeightedExit.lifted_relation,``AK3.WeightedExit.kills_f,
    ``AK3.WeightedExit.seeds_fix,``AK3.WeightedExit.x_step,``AK3.WeightedExit.y_step] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
