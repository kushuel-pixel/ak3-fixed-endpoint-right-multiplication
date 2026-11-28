import AK3Lift
import Mathlib.Tactic.Ring

/-! An integral class-two probe. Its central coordinate counts the cross term
x-degree(first factor) * y-degree(second factor) in a product. -/
namespace AK3.Lift
open Verify.AtomicSemantics

@[ext] structure Heis where
  dx : ℤ
  dy : ℤ
  center : ℤ
  deriving DecidableEq

theorem Heis.ext_coords {p q : Heis} (hx : p.dx=q.dx) (hy : p.dy=q.dy)
    (hc : p.center=q.center) : p=q := by cases p; cases q; congr

instance : One Heis := ⟨⟨0,0,0⟩⟩
instance : Mul Heis := ⟨fun p q => ⟨p.dx+q.dx, p.dy+q.dy, p.center+q.center+p.dx*q.dy⟩⟩
instance : Inv Heis := ⟨fun p => ⟨-p.dx,-p.dy,-p.center+p.dx*p.dy⟩⟩

@[simp] theorem dx_mul (p q : Heis) : (p*q).dx = p.dx+q.dx := rfl
@[simp] theorem dy_mul (p q : Heis) : (p*q).dy = p.dy+q.dy := rfl
@[simp] theorem center_mul (p q : Heis) : (p*q).center = p.center+q.center+p.dx*q.dy := rfl
@[simp] theorem dx_inv (p : Heis) : p⁻¹.dx = -p.dx := rfl
@[simp] theorem dy_inv (p : Heis) : p⁻¹.dy = -p.dy := rfl
@[simp] theorem center_inv (p : Heis) : p⁻¹.center = -p.center+p.dx*p.dy := rfl
@[simp] theorem one_dx : (1 : Heis).dx = 0 := rfl
@[simp] theorem one_dy : (1 : Heis).dy = 0 := rfl
@[simp] theorem one_center : (1 : Heis).center = 0 := rfl

instance : Group Heis where
  mul_assoc a b c := by apply Heis.ext_coords <;> simp <;> ring
  one_mul a := by apply Heis.ext_coords <;> simp
  mul_one a := by apply Heis.ext_coords <;> simp
  inv_mul_cancel a := by apply Heis.ext_coords <;> simp

def hx : Heis := ⟨1,0,0⟩
def hy : Heis := ⟨0,1,0⟩
def heisMap : Verify.F →* Heis := FreeGroup.lift (fun i : Fin 2 => if i = 0 then hx else hy)
theorem heis_x : heisMap Verify.x = hx := by simp [heisMap, Verify.x]
theorem heis_y : heisMap Verify.y = hy := by simp [heisMap, Verify.y]

variable {C : Type*} [Group C]
/-- Run in C × Heis so the two tests are imposed on the very same move list. -/
private def framed (u : C) (k l : ℤ) : (C × Heis) × (C × Heis) :=
  ((u,⟨0,-1,k⟩),(1,⟨1,0,l⟩))

private theorem step_first_up (x y u : C) (k l : ℤ) :
    imageRun (x,hx) (y,hy) twist (framed u k l) = framed u (k+1) l := by
  rw [twist_action]
  simp [framed, Prod.ext_iff, Heis.ext_iff, hy]


private def untwist : List Move := [.m12,.m2,.m13,.m3]

private theorem step_first_down (x y u : C) (k l : ℤ) :
    imageRun (x,hx) (y,hy) untwist (framed u k l) = framed u (k-1) l := by
  simp [imageRun, imageStep, framed, untwist, Prod.ext_iff, Heis.ext_iff, hy]
  ring

private theorem step_second_up (x y u : C) (k l : ℤ) :
    imageRun (x,hx) (y,hy) [.m13] (framed u k l) = framed u k (l+1) := by
  simp [imageRun, imageStep, framed, Prod.ext_iff, Heis.ext_iff, hy]


private theorem step_second_down (x y u : C) (k l : ℤ) :
    imageRun (x,hx) (y,hy) [.m12] (framed u k l) = framed u k (l-1) := by
  simp [imageRun, imageStep, framed, Prod.ext_iff, Heis.ext_iff, hy]
  ring

private theorem repeat_add {α : Type*} (run : List Move → α → α)
    (append : ∀ m n s, run (m ++ n) s = run n (run m s))
    (param : ℤ → α) (pos neg : List Move)
    (hp : ∀ k, run pos (param k) = param (k+1))
    (hn : ∀ k, run neg (param k) = param (k-1)) (s t : ℤ) :
    ∃ ms, run ms (param s) = param t := by
  suffices all_steps : ∀ n : ℕ,
      (∃ ms, run ms (param s) = param (s+n)) ∧
      (∃ ms, run ms (param s) = param (s-n)) by
    rcases le_total s t with h | h
    · obtain ⟨ms, hm⟩ := (all_steps (t-s).toNat).1
      exact ⟨ms, by convert hm using 2; omega⟩
    · obtain ⟨ms, hm⟩ := (all_steps (s-t).toNat).2
      exact ⟨ms, by convert hm using 2; omega⟩
  intro n
  induction n with
  | zero =>
    exact ⟨⟨pos ++ neg, by simp [append, hp, hn]⟩, ⟨pos ++ neg, by simp [append, hp, hn]⟩⟩
  | succ n ih =>
    obtain ⟨⟨ms,hms⟩,⟨ns,hns⟩⟩ := ih
    exact ⟨⟨ms ++ pos, by rw [append,hms,hp]; congr 1; omega⟩,
      ⟨ns ++ neg, by rw [append,hns,hn]; congr 1; omega⟩⟩

/-- At the endpoint exponent vectors, every pair of central errors can be removed
simultaneously while restoring the same quotient pair (u,1). -/
theorem correct_centers (x y u : C) (k l target₁ target₂ : ℤ) :
    ∃ ms : List Move, imageRun (x,hx) (y,hy) ms
      ((u,(⟨0,-1,k⟩ : Heis)),(1,(⟨1,0,l⟩ : Heis))) =
      ((u,(⟨0,-1,target₁⟩ : Heis)),(1,(⟨1,0,target₂⟩ : Heis))) := by
  let run := imageRun (x,hx) (y,hy)
  have append (m n : List Move) (s) : run (m ++ n) s = run n (run m s) := List.foldl_append ..
  obtain ⟨ms,hm⟩ := repeat_add run append (fun z => framed u z l) twist untwist
    (fun z => step_first_up x y u z l) (fun z => step_first_down x y u z l) k target₁
  obtain ⟨ns,hn⟩ := repeat_add run append (framed u target₁) [.m13] [.m12]
    (step_second_up x y u target₁) (step_second_down x y u target₁) l target₂
  exact ⟨ms ++ ns, (append _ _ _).trans (hm ▸ hn)⟩

/-- Remove the residual x-degree of row one by adding or subtracting row two. -/
private theorem correct_shear (x y u : C) (d k l t₁ t₂ : ℤ) :
    ∃ ms : List Move, imageRun (x,hx) (y,hy) ms
      ((u,(⟨d,-1,k⟩ : Heis)),(1,(⟨1,0,l⟩ : Heis))) = framed u t₁ t₂ := by
  let run := imageRun (x,hx) (y,hy)
  let param (j : ℤ) : (C × Heis) × (C × Heis) :=
    ((u,⟨j,-1,k+(j-d)*l⟩),(1,⟨1,0,l⟩))
  have append (m n : List Move) (s) : run (m ++ n) s = run n (run m s) := List.foldl_append ..
  have hp (j : ℤ) : run [.m2] (param j) = param (j+1) := by
    simp [param,run,imageRun,imageStep,Prod.ext_iff,Heis.ext_iff]
    ring
  have hn (j : ℤ) : run [.m3] (param j) = param (j-1) := by
    simp [param,run,imageRun,imageStep,Prod.ext_iff,Heis.ext_iff]
    constructor <;> ring
  obtain ⟨ms,hm⟩ := repeat_add run append param [.m2] [.m3] hp hn d 0
  obtain ⟨ns,hn'⟩ := correct_centers x y u (k+(0-d)*l) l t₁ t₂
  refine ⟨ms ++ ns, ?_⟩
  have eqStart : param d = ((u,⟨d,-1,k⟩),(1,⟨1,0,l⟩)) := by simp [param]
  rw [← eqStart, show imageRun (x,hx) (y,hy) (ms ++ ns) (param d) = _ from append ms ns _, hm]
  exact hn'

theorem correct_projected_hit (x y u : C) (p q : Heis)
    (hp : p.dy = -1) (hq : q.dy = 0) (hunit : q.dx = 1 ∨ q.dx = -1) (t₁ t₂ : ℤ) :
    ∃ ms : List Move, imageRun (x,hx) (y,hy) ms ((u,p),(1,q)) =
      ((u,(⟨0,-1,t₁⟩ : Heis)),(1,(⟨1,0,t₂⟩ : Heis))) := by
  obtain ⟨d,py,k⟩ := p
  obtain ⟨e,qy,l⟩ := q
  change py = -1 at hp
  change qy = 0 at hq
  change e = 1 ∨ e = -1 at hunit
  subst py; subst qy
  rcases hunit with rfl|rfl
  · exact correct_shear x y u d k l t₁ t₂
  · obtain ⟨ms,hm⟩ := correct_shear x y u d k (-l) t₁ t₂
    refine ⟨.m1 :: ms, ?_⟩
    have flip : imageStep (x,hx) (y,hy) .m1
        ((u,(⟨d,-1,k⟩ : Heis)),(1,(⟨-1,0,l⟩ : Heis))) =
        ((u,(⟨d,-1,k⟩ : Heis)),(1,(⟨1,0,-l⟩ : Heis))) := by
      simp [imageStep,Prod.ext_iff,Heis.ext_iff]
    change imageRun _ _ ms (imageStep ..) = _
    rw [flip]; exact hm

end AK3.Lift
