import FaceIndex
import Mathlib.GroupTheory.Perm.Fin

namespace AK3.SSeven.FreeCap.SewnCount
open Equiv

def liftRows (ds : List Cell) : (∀ f : FaceId ds, Equiv.Perm (Slot f)) →* Equiv.Perm (Place ds) where
  toFun := Equiv.sigmaCongrRight
  map_one' := by ext ⟨f,i⟩ <;> rfl
  map_mul' a b := by ext ⟨f,i⟩ <;> rfl

def faceForward (ds : List Cell) : Equiv.Perm (Place ds) :=
  liftRows ds (fun f => finRotate ((Blocks ds)[f.val]).length)

theorem face_pow {ds : List Cell} (f : FaceId ds) (i : Slot f) (n : ℤ) :
    (faceForward ds ^ n) ⟨f,i⟩ = ⟨f,(finRotate ((Blocks ds)[f.val]).length ^ n) i⟩ := by
  rw [faceForward,←map_zpow]
  rfl

theorem rotate_reaches {m : Nat} (i j : Fin m) :
    (finRotate m).SameCycle i j := by
  by_cases h : 2≤m
  · have nf (x : Fin m) : finRotate m x ≠ x := by
      intro eq
      have : NeZero m := ⟨by omega⟩
      rw [finRotate_apply] at eq
      have e := congrArg Fin.val eq
      have h1 : 1 < m := by omega
      change (x.val+(1%m))%m=x.val at e
      rw [Nat.mod_eq_of_lt h1] at e
      have hx := x.isLt
      by_cases hlt : x.val+1<m
      · rw [Nat.mod_eq_of_lt hlt] at e
        omega
      · have mEq : x.val+1=m := by omega
        rw [mEq,Nat.mod_self] at e
        omega
    exact (isCycle_finRotate_of_le h).sameCycle (nf i) (nf j)
  · have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    exact e.sameCycle _

theorem same_face {ds : List Cell} (a b : Place ds) :
    (faceForward ds).SameCycle a b ↔ a.1=b.1 := by
  constructor
  · rintro ⟨n,e⟩
    cases a with
    | mk f i =>
      rw [face_pow] at e
      have he := congrArg (fun x : Place ds => x.1) e
      exact he
  · rcases a with ⟨f,i⟩
    rcases b with ⟨g,j⟩
    intro h
    change f=g at h
    subst g
    obtain ⟨n,en⟩ := rotate_reaches i j
    exact ⟨n,by rw [face_pow,en]⟩

abbrev Orbits {D : Type} (p : Equiv.Perm D) := Quotient (Equiv.Perm.SameCycle.setoid p)

def start {ds : List Cell} (f : FaceId ds) : Place ds := ⟨f,⟨0,face_nonempty f⟩⟩

/-- The cycles of the concrete face successor are exactly the nonempty
inner boundary lists; no extra face was assigned to an orbit. -/
def faceEquiv (ds : List Cell) : Orbits (faceForward ds) ≃ FaceId ds where
  toFun := Quotient.lift Sigma.fst (fun a b e => (same_face a b).mp e)
  invFun f := Quotient.mk _ (start f)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact Quotient.sound ((same_face (start x.1) x).mpr rfl)
  right_inv _ := rfl

theorem face_count (ds : List Cell) :
    Nat.card (Orbits (faceForward ds)) = ds.length+1 := by
  rw [Nat.card_congr (faceEquiv ds),Nat.card_fin]
  exact Scaffold.inner_count 0 ds

#print axioms same_face
#print axioms face_count
end AK3.SSeven.FreeCap.SewnCount
