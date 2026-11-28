import ActualCensus

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv SewnCount Switch BandDeletion
variable {D C : Type} [Finite D] (p : Perm D) (tag : D → C)
variable (inv : ∀ x, tag (p x)=tag x)

def tagOrbit : Orbits p → C :=
  Quotient.lift tag (fun _ _ h => same_from_step (fun x => (inv x).symm) h)

def fiberPerm (k : C) : Perm (Fiber tag k) :=
  p.subtypePerm (fun x => by rw [inv x])

omit [Finite D] in
theorem fiber_same (k : C) (a b : Fiber tag k) :
    (fiberPerm p tag inv k).SameCycle a b ↔ p.SameCycle a.val b.val := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [fiberPerm,Equiv.Perm.subtypePerm_zpow] at h
    exact congrArg (fun x : Fiber tag k => x.val) h
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [fiberPerm,Equiv.Perm.subtypePerm_zpow]
    exact Subtype.ext h

def orbitToFiber (k : C) : Orbits (fiberPerm p tag inv k) → Fiber (tagOrbit p tag inv) k :=
  Quotient.lift (fun x => ⟨Quotient.mk _ x.val,x.property⟩) (by
    intro a b h
    exact Subtype.ext (Quotient.sound ((fiber_same p tag inv k a b).mp h)))

theorem otf_inj (k : C) : Function.Injective (orbitToFiber p tag inv k) := by
  intro a b e
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      have h : (Quotient.mk _ a.val : Orbits p) = Quotient.mk _ b.val :=
        congrArg Subtype.val e
      exact Quotient.sound ((fiber_same p tag inv k a b).mpr (Quotient.exact h))

theorem otf_surj (k : C) : Function.Surjective (orbitToFiber p tag inv k) := by
  rintro ⟨q,h⟩
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk _ (⟨x,h⟩ : Fiber tag k),rfl⟩

noncomputable def orbitFiberEquiv (k : C) :
    Orbits (fiberPerm p tag inv k) ≃ Fiber (tagOrbit p tag inv) k :=
  Equiv.ofBijective (orbitToFiber p tag inv k) ⟨otf_inj p tag inv k,otf_surj p tag inv k⟩

variable [DecidableEq D]

theorem face_stays (tr : List (D×D)) (x : D) :
    cls p tr (faces p tr x) = cls p tr x := by
  exact Quotient.sound (face_within p tr (show (faces p tr).SameCycle (faces p tr x) x from
    (show (faces p tr).SameCycle x (faces p tr x) from ⟨1,by simp⟩).symm))

noncomputable def localV (tr : List (D×D)) (k : Components p tr) :=
  fiberPerm p (cls p tr) (fun x => (cls_rot p tr x).symm) k

noncomputable def localF (tr : List (D×D)) (k : Components p tr) :=
  fiberPerm (faces p tr) (cls p tr) (face_stays p tr) k

omit [DecidableEq D] in
theorem local_v_count (tr : List (D×D)) (k : Components p tr) :
    Nat.card (Orbits (localV p tr k)) = Nat.card (Fiber (vTag p tr) k) :=
  Nat.card_congr (orbitFiberEquiv p (cls p tr) (fun x => (cls_rot p tr x).symm) k)

theorem local_f_count (tr : List (D×D)) (k : Components p tr) :
    Nat.card (Orbits (localF p tr k)) = Nat.card (Fiber (fTag p tr) k) :=
  Nat.card_congr (orbitFiberEquiv (faces p tr) (cls p tr) (face_stays p tr) k)

#print axioms orbitFiberEquiv
#print axioms local_v_count
#print axioms local_f_count
end AK3.SSeven.FreeCap.ComponentCensus
