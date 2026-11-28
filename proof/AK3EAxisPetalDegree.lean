import AK3EAxisPetalLaps
import AK3Class31Height
namespace AK3.ESymbolic.Axis
open Verify.AtomicSemantics (Word Letter)
open AK3.Terminal.SPSM.E3Graph
open AK3.Class31Height (det exponent exponent_mul exponent_inv)
open AK3.EUniqueBridge.Fixture (leftWord rightWord)
open FreeGroup (mk invRev)

def wordDegree (i : Fin 2) : Word→Int
  | [] => 0
  | a::w => (if a.1=i then if a.2 then 1 else -1 else 0)+wordDegree i w

theorem degree_mk (i : Fin 2) (w : Word) : exponent i (mk w)=wordDegree i w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show a::w=[a]++w from rfl,←FreeGroup.mul_mk,exponent_mul,ih]
    unfold exponent
    rw [FreeGroup.lift_mk]
    cases a with
    | mk g b =>
      fin_cases g <;> fin_cases i <;> cases b <;> rfl

def orientSign (sg : Bool) : Int := if sg then 1 else -1
def petalWord (s : Bool) : Word := if s then rightWord else leftWord

theorem checked_petal_degree : ∀ r sg,
    wordDegree 0 (Short.period r sg)=(if Long.pside r then orientSign sg else 0) ∧
    wordDegree 1 (Short.period r sg)=(if Long.pside r then 0 else -orientSign sg) := by
  decide +kernel

theorem exponent_pow_nat (i : Fin 2) (u : Verify.F) (n : Nat) :
    exponent i (u^n)=(n:Int)*exponent i u := by
  induction n with
  | zero => simp [exponent]
  | succ n ih =>
    rw [pow_succ,exponent_mul,ih,Nat.cast_succ]
    ring

theorem petal_laps_degree {r sg n} {u : Verify.F} (h : u=mk (laps (Short.period r sg) n)) :
    exponent 0 u= (n:Int)*(if Long.pside r then orientSign sg else 0) ∧
    exponent 1 u= (n:Int)*(if Long.pside r then 0 else -orientSign sg) := by
  rw [h,laps_value,exponent_pow_nat,exponent_pow_nat,degree_mk,degree_mk,
    (checked_petal_degree r sg).1,(checked_petal_degree r sg).2]
  exact ⟨rfl,rfl⟩

theorem petal_unimodular {u v : Verify.F} {r s sg tg n m}
    (X : u=mk (laps (Short.period r sg) n)) (Y : v=mk (laps (Short.period s tg) m))
    (hn : 0<n) (hm : 0<m) (D : (det (u,v)).natAbs=1) :
    Long.pside r≠Long.pside s ∧ n=1 ∧ m=1 := by
  obtain ⟨U,V⟩ := petal_laps_degree X
  obtain ⟨P,Q⟩ := petal_laps_degree Y
  simp only [det,U,V,P,Q] at D
  have normal : (-(n:Int)*(m:Int)).natAbs=n*m ∧ ((n:Int)*(m:Int)).natAbs=n*m := by
    simp [Int.natAbs_mul]
  have R : Long.pside r≠Long.pside s ∧ n*m=1 := by
    cases es : Long.pside r <;> cases et : Long.pside s <;>
      cases sg <;> cases tg <;> simp [es,et,orientSign,Int.natAbs_mul] at D ⊢ <;>
      simpa [Int.natAbs_mul] using D
  have A : n=1 := by
    have t := Nat.mul_le_mul_left n (show 1≤m by omega)
    exact le_antisymm (show n≤1 by simpa [R.2] using t) (show 1≤n by omega)
  have B : m=1 := by simpa [A] using R.2
  exact ⟨R.1,A,B⟩

theorem period_cyclic_split : ∀ r : Fin 22, ∀ sg : Bool,
    ∃ k : Fin 14,
      let w := if sg then petalWord (Long.pside r) else invRev (petalWord (Long.pside r))
      w.drop k.val++w.take k.val=Short.period r sg := by decide +kernel

theorem period_conjugate {r sg} :
    ∃ c : Verify.F, (mk (Short.period r sg) : Verify.F)=
      conjugate c (if sg then mk (petalWord (Long.pside r)) else (mk (petalWord (Long.pside r)))⁻¹) := by
  obtain ⟨k,H⟩ := period_cyclic_split r sg
  let w := if sg then petalWord (Long.pside r) else invRev (petalWord (Long.pside r))
  change w.drop k.val++w.take k.val=Short.period r sg at H
  have C : (mk w : Verify.F)=(mk (w.take k.val))*(mk (w.drop k.val)) :=
    by rw [FreeGroup.mul_mk,List.take_append_drop]
  have Q : (mk w : Verify.F)=(if sg then mk (petalWord (Long.pside r)) else (mk (petalWord (Long.pside r)))⁻¹) := by
    cases sg <;> simp [w,FreeGroup.inv_mk]
  refine ⟨(mk (w.take k.val))⁻¹,?_⟩
  rw [←Q,C,←H,←FreeGroup.mul_mk]
  unfold conjugate
  group

open Lean in
run_cmd do
  for d in [``degree_mk,``checked_petal_degree,``petal_unimodular,``period_conjugate] do
    unless (← Lean.collectAxioms d).all (fun a=>[``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms in {d}"
end AK3.ESymbolic.Axis
