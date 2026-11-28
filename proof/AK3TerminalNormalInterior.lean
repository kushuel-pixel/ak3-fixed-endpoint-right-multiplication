import AK3WeightedExitBrittonSpelling

namespace AK3.Terminal.Normalize
open AK3.Class31Orbit (fQuot fPi fx fy)
open AK3.WeightedExit.BrittonSpelling (Segment eval factor allowed)
open AK3.RestartFreeY (pinch pinchInv)

abbrev Stack := ℤ × List Segment
abbrev Letter := Fin 2 × Bool

def inner : List Segment → Bool
  | [] => true
  | [_] => true
  | a::b::s => allowed a b && inner (b::s)

def stable (sg : Bool) : fQuot := if sg then fx else fx⁻¹

def interp (p : Stack) : fQuot := fy^p.1*eval p.2

def pushX (sg : Bool) : Stack → Stack
  | (n,[]) => (0,[(sg,n)])
  | (n,a::s) =>
      if allowed (sg,n) a then (0,(sg,n)::a::s)
      else ((if sg then 3*(n/4) else 4*(n/3))+a.2,s)

def push (l : Letter) (p : Stack) : Stack :=
  if l.1=0 then pushX l.2 p else (p.1+(if l.2 then 1 else -1),p.2)

def interior : List Letter → Stack
  | [] => (0,[])
  | l::w => push l (interior w)

theorem eval_cons (a : Segment) (s : List Segment) :
    eval (a::s)=stable a.1*fy^a.2*eval s := rfl

theorem pinch_eval (sg : Bool) (n : ℤ) (a : Segment)
    (h : allowed (sg,n) a=false) :
    stable sg*fy^n*stable a.1=fy^(if sg then 3*(n/4) else 4*(n/3)) := by
  rcases a with ⟨b,e⟩
  cases sg <;> cases b <;> simp [allowed,stable] at h ⊢
  · have hn : n=3*(n/3) := by omega
    nth_rw 1 [hn]
    exact pinch _
  · have hn : n=4*(n/4) := by omega
    nth_rw 1 [hn]
    exact pinchInv _

theorem inner_tail (a : Segment) (s : List Segment)
    (h : inner (a::s)=true) : inner s=true := by
  cases s with
  | nil => rfl
  | cons b s => exact ((show (allowed a b && inner (b::s))=true from h) |> Bool.and_eq_true_iff.mp).2

theorem pushX_good (sg : Bool) (p : Stack) (h : inner p.2=true) :
    inner (pushX sg p).2=true := by
  rcases p with ⟨n,_|⟨a,s⟩⟩
  · rfl
  · by_cases hc : allowed (sg,n) a=true
    · simpa [pushX,hc,inner] using h
    · simpa [pushX,hc] using inner_tail a s h

theorem pushX_eval (sg : Bool) (p : Stack) :
    interp (pushX sg p)=stable sg*interp p := by
  rcases p with ⟨n,_|⟨a,s⟩⟩
  · simp [pushX,interp,eval,factor,stable]
  · by_cases hc : allowed (sg,n) a=true
    · simp [pushX,hc,interp,eval_cons,mul_assoc]
    · have hz : allowed (sg,n) a=false := by
        cases e : allowed (sg,n) a <;> simp_all
      simp only [pushX,hz,Bool.false_eq_true,↓reduceIte,interp,eval_cons]
      rw [zpow_add,←pinch_eval sg n a hz]
      group

private theorem letter_eval (l : Letter) :
    fPi (FreeGroup.mk [l]) =
      if l.1=0 then stable l.2 else fy^(if l.2 then (1:ℤ) else -1) := by
  rcases l with ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

theorem push_eval (l : Letter) (p : Stack) :
    interp (push l p)=fPi (FreeGroup.mk [l])*interp p := by
  rw [letter_eval]
  by_cases h : l.1=0
  · simpa [push,h] using pushX_eval l.2 p
  · simp only [push,h,↓reduceIte,interp]
    rw [add_comm p.1,zpow_add,mul_assoc]

theorem interior_exact (w : List Letter) :
    interp (interior w)=fPi (FreeGroup.mk w) ∧ inner (interior w).2=true := by
  induction w with
  | nil => exact ⟨by change fy^(0:ℤ)*1=fPi 1; rw [zpow_zero,mul_one,map_one],rfl⟩
  | cons l w ih =>
    constructor
    · rw [interior,push_eval,ih.1,←map_mul,FreeGroup.mul_mk]
      rfl
    · rw [interior]
      by_cases h : l.1=0
      · simpa [push,h] using pushX_good l.2 (interior w) ih.2
      · simpa [push,h] using ih.2

open Lean in
run_cmd do
  for d in [``pinch_eval,``pushX_good,``pushX_eval,``interior_exact] do
    let used ← Lean.collectAxioms d
    unless used.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"

end AK3.Terminal.Normalize
