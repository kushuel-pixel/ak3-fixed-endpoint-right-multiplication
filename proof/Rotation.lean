import LiftSchedule

namespace AK3.SSeven.FreeCap.BandOverlay
open Equiv Switch CapSchedule
variable {B I : Type}

abbrev Old (B I : Type) := B ⊕ I
abbrev New (B I : Type) := (B×Bool) ⊕ I

def addPorts : (Old B I ⊕ B) ≃ New B I where
  toFun
    | .inl (.inl b) => original b
    | .inl (.inr i) => .inr i
    | .inr b => port b
  invFun
    | .inl (b,false) => .inl (.inl b)
    | .inl (b,true) => .inr b
    | .inr i => .inl (.inr i)
  left_inv x := by rcases x with (b|i)|b <;> rfl
  right_inv x := by rcases x with ⟨b,k⟩|i; cases k <;> rfl; rfl

def aug (a : Perm (Old B I)) (p : Perm B) : Perm (New B I) :=
  addPorts.symm.trans ((Equiv.sumCongr a p).trans addPorts)

@[simp] theorem aug_port (a : Perm (Old B I)) (p : Perm B) (b : B) :
    aug a p (port b) = port (p b) := rfl

@[simp] theorem aug_lift (a : Perm (Old B I)) (p : Perm B) (x : Old B I) :
    aug a p (addPorts (.inl x)) = addPorts (.inl (a x)) := by
  cases x <;> rfl

theorem aug_prod (a a' : Perm (Old B I)) (p p' : Perm B) :
    aug a p * aug a' p' = aug (a*a') (p*p') := by
  ext d
  rcases addPorts.surjective d with ⟨x,rfl⟩
  rcases x with x | b
  · simp only [Perm.mul_apply,aug_lift]
  · change aug a p (aug a' p' (port b)) = aug (a*a') (p*p') (port b)
    simp only [aug_port,Perm.mul_apply]

def rotation (a : Perm (Old B I)) (p : Perm B) (q : Perm I) : Perm (New B I) :=
  overlay p q * aug a 1

/-- Adding any permutation of the extra ports leaves the rotation
permutation of the original vertices fixed. Traversal on the inner
faces does not change. -/
theorem rotation_face (a : Perm (Old B I)) (aa : ∀ x, a (a x)=x)
    (p b : Perm B) (q : Perm I) :
    rotation a p q * aug a b = overlay (p*b) q := by
  have a1 : a*a=1 := by ext x; exact aa x
  rw [rotation,mul_assoc,aug_prod,a1,one_mul]
  ext d
  rcases d with ⟨d,k⟩|i
  · cases k
    · change overlay p q (aug (1 : Perm (Old B I)) b (addPorts (.inl (.inl d)))) = _
      rw [aug_lift]
      rfl
    · change overlay p q (aug (1 : Perm (Old B I)) b (port d)) = overlay (p*b) q (port d)
      simp [Perm.mul_apply]
  · change overlay p q (aug (1 : Perm (Old B I)) b (addPorts (.inl (.inr i)))) = _
    rw [aug_lift]
    rfl

def bandPerm [DecidableEq B] (tr : List (B×B)) : Perm B :=
  (tr.map fun p => Equiv.swap p.1 p.2).prod

theorem safe_selects_bands [DecidableEq B] {label : B → Letter} {p r : Perm B} {tr : List (B×B)}
    (h : Safe label p r tr) : r = p*bandPerm tr := by
  induction h with
  | done => simp [bandPerm]
  | attach _ _ _ _ ih => simpa [bandPerm,twist,mul_assoc] using ih

#print axioms rotation_face
#print axioms safe_selects_bands
end AK3.SSeven.FreeCap.BandOverlay
