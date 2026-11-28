import AK3RestartYFreeAlgebra
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity

namespace AK3.RestartFreeY
open AK3.Class31Orbit (fQuot fNormal fPi fx fy)
open AK3.RestartCoset
noncomputable section

def Smooth (n : ℕ) : Prop := ∃ r s : ℕ, n = 3^r * 4^s

theorem smooth_one : Smooth 1 := ⟨0,0,by decide⟩
theorem smooth_three : Smooth 3 := ⟨1,0,by decide⟩
theorem smooth_four : Smooth 4 := ⟨0,1,by decide⟩

theorem smooth_mul {a b : ℕ} (ha : Smooth a) (hb : Smooth b) : Smooth (a*b) := by
  obtain ⟨i,j,rfl⟩ := ha
  obtain ⟨k,l,rfl⟩ := hb
  exact ⟨i+k,j+l,by rw [pow_add,pow_add]; ac_rfl⟩

theorem smooth_pos {n : ℕ} (h : Smooth n) : 0<n := by
  obtain ⟨i,j,rfl⟩ := h
  positivity

theorem comm_power (g : fQuot) (a b : ℕ)
    (h : fy^a * g = g * fy^b) (n : ℕ) :
    fy^(a*n) * g = g * fy^(b*n) := by
  have e : g⁻¹ * fy^a * g = fy^b := by
    calc
      _ = g⁻¹ * (fy^a * g) := by group
      _ = _ := by rw [h]; group
  have ep := map_pow (MulAut.conj g⁻¹).toMonoidHom (fy^a) n
  change g⁻¹ * (fy^a)^n * (g⁻¹)⁻¹ = (g⁻¹ * fy^a * (g⁻¹)⁻¹)^n at ep
  rw [inv_inv,e,← pow_mul,← pow_mul] at ep
  calc
    _ = g * (g⁻¹ * fy^(a*n) * g) := by group
    _ = _ := by rw [ep]

theorem comm_power_int (g : fQuot) (a b : ℤ)
    (h : fy^a * g = g * fy^b) (n : ℤ) :
    fy^(a*n) * g = g * fy^(b*n) := by
  have e : g⁻¹ * fy^a * g = fy^b := by
    calc
      _ = g⁻¹ * (fy^a * g) := by group
      _ = _ := by rw [h]; group
  have ep := map_zpow (MulAut.conj g⁻¹).toMonoidHom (fy^a) n
  change g⁻¹ * (fy^a)^n * (g⁻¹)⁻¹ = (g⁻¹ * fy^a * (g⁻¹)⁻¹)^n at ep
  rw [inv_inv,e,← zpow_mul,← zpow_mul] at ep
  calc
    _ = g * (g⁻¹ * fy^(a*n) * g) := by group
    _ = _ := by rw [ep]

def SmoothComm (g : fQuot) : Prop :=
  ∃ a b : ℕ, Smooth a ∧ Smooth b ∧ fy^a * g = g * fy^b

theorem smooth_comm_inv {g : fQuot} (hg : SmoothComm g) : SmoothComm g⁻¹ := by
  obtain ⟨a,b,ha,hb,e⟩ := hg
  refine ⟨b,a,hb,ha,?_⟩
  calc
    _ = g⁻¹ * (g * fy^b) * g⁻¹ := by group
    _ = _ := by rw [← e]; group

theorem smooth_comm_mul {g h : fQuot} (hg : SmoothComm g)
    (hh : SmoothComm h) : SmoothComm (g*h) := by
  obtain ⟨a,b,ha,hb,e⟩ := hg
  obtain ⟨c,d,hc,hd,f⟩ := hh
  refine ⟨a*c,d*b,smooth_mul ha hc,smooth_mul hd hb,?_⟩
  calc
    _ = (fy^(a*c) * g) * h := by group
    _ = g * (fy^(b*c) * h) := by rw [comm_power g a b e c,mul_assoc]
    _ = g * (fy^(c*b) * h) := by rw [Nat.mul_comm b c]
    _ = _ := by rw [comm_power h c d f b,← mul_assoc]

theorem smooth_comm (g : fQuot) : SmoothComm g := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective fNormal g
  change SmoothComm (fPi w)
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · rw [map_one]
    exact ⟨1,1,smooth_one,smooth_one,by simp⟩
  · intro n
    fin_cases n
    · change SmoothComm fx
      refine ⟨3,4,smooth_three,smooth_four,?_⟩
      have e : fx⁻¹ * fy^(3:ℕ) * fx = fy^(4:ℕ) := pinch 1
      calc
        _ = fx * (fx⁻¹ * fy^(3:ℕ) * fx) := by group
        _ = _ := by rw [e]
    · change SmoothComm fy
      exact ⟨1,1,smooth_one,smooth_one,by rfl⟩
  · intro a ha
    rw [map_inv]
    exact smooth_comm_inv ha
  · intro a b ha hb
    rw [map_mul]
    exact smooth_comm_mul ha hb

theorem transport_period (J : Subgroup fQuot) (g : fQuot) (c : Cos J) (n : ℤ)
    (hn : n ≠ 0) (h : rightMove J (fy^n) (rightMove J g c) = rightMove J g c) :
    ∃ m : ℤ, m ≠ 0 ∧ rightMove J (fy^m) c = c := by
  obtain ⟨a,b,ha,_,e⟩ := smooth_comm g
  have hpow (k : ℕ) : rightMove J ((fy^n)^k) (rightMove J g c) = rightMove J g c := by
    induction k with
    | zero => rw [pow_zero,rightMove_one]
    | succ k ih => rw [pow_succ,rightMove_mul,ih,h]
  have m := hpow b
  rw [← zpow_natCast (fy^n) b,← zpow_mul,mul_comm n (b:ℤ)] at m
  have e' : fy^((a:ℤ)*n) * g = g * fy^((b:ℤ)*n) :=
    comm_power_int g a b (by simpa only [zpow_natCast] using e) n
  refine ⟨(a:ℤ)*n,mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt (smooth_pos ha))) hn,?_⟩
  apply (rightPerm J g).injective
  change rightMove J g (rightMove J (fy^((a:ℤ)*n)) c) = rightMove J g c
  rw [← rightMove_mul,e',rightMove_mul,m]

end
open Lean in
run_cmd do
  for n in [``smooth_comm,``comm_power_int,``transport_period] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFreeY
