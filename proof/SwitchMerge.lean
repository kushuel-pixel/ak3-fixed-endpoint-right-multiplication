import SwitchOrbit

namespace AK3.SSeven.FreeCap.Switch
open Equiv SewnCount

def Collapse {D : Type} (a b : D) (x y : D) : Prop := x=a ∧ y=b

theorem same_from_step {D T : Type} [Finite D] {p : Equiv.Perm D} {f : D → T}
    (s : ∀ x, f x=f (p x)) {x y : D} (h : p.SameCycle x y) : f x=f y := by
  obtain ⟨n,hlt,hn⟩ := Perm.SameCycle.exists_pow_eq' h
  rw [←hn]
  clear h hlt hn y
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,←s,←ih]

theorem swap_respects_value {D T : Type} [DecidableEq D]
    {f : D → T} {a b : D} (h : f a=f b) (x : D) :
    f (Equiv.swap a b x)=f x := by
  rw [Equiv.swap_apply_def]
  split_ifs with ha hb
  · rw [ha,h]
  · rw [hb,h]
  · rfl

section
variable {D : Type} [DecidableEq D] [Finite D]

abbrev orbitRep (p : Perm D) (x : D) : Orbits p := Quotient.mk _ x

omit [DecidableEq D] [Finite D] in
theorem orbit_step (p : Perm D) (x : D) : orbitRep p x=orbitRep p (p x) :=
  Quotient.sound (show p.SameCycle x (p x) from ⟨1,by simp⟩)

def collapsed (p : Perm D) (a b : D) :=
  Quot (Collapse (orbitRep p a) (orbitRep p b))

abbrev classAfter (p : Perm D) (a b : D) (x : D) : collapsed p a b :=
  Quot.mk _ (orbitRep p x)

omit [DecidableEq D] [Finite D] in
theorem classAfter_bridge (p : Perm D) (a b : D) :
    classAfter p a b a = classAfter p a b b :=
  Quot.sound (show Collapse _ _ (orbitRep p a) (orbitRep p b) from ⟨rfl,rfl⟩)

omit [Finite D] in
theorem twist_respects_collapse (p : Perm D) (a b x : D) :
    classAfter p a b x=classAfter p a b (twist p a b x) := by
  change classAfter p a b x=classAfter p a b (p (Equiv.swap a b x))
  have e := swap_respects_value (classAfter_bridge p a b) x
  exact e.symm.trans (congrArg (Quot.mk _) (orbit_step p _))

/-- If the switched permutation joins the two marked points, its orbits
are exactly the old orbit set with the two marked classes identified. -/
def mergedEquiv (p : Perm D) (a b : D)
    (joined : (twist p a b).SameCycle a b) :
    Orbits (twist p a b) ≃ collapsed p a b where
  toFun := Quotient.lift (classAfter p a b) (fun _ _ h =>
    same_from_step (twist_respects_collapse p a b) h)
  invFun := Quot.lift (Quotient.lift (orbitRep (twist p a b)) (by
    intro x y j
    apply same_from_step _ j
    intro d
    have h : orbitRep (twist p a b) a=orbitRep (twist p a b) b := Quotient.sound joined
    have r := swap_respects_value h d
    have st := orbit_step (twist p a b) (Equiv.swap a b d)
    have e : (twist p a b) (Equiv.swap a b d) = p d := by
      change p (Equiv.swap a b (Equiv.swap a b d)) = p d
      simp
    rw [e] at st
    exact r.symm.trans st)) (by
      rintro x y ⟨rfl,rfl⟩
      exact Quotient.sound joined)
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun y => Quotient.inductionOn y (fun _ => rfl))
end

#print axioms mergedEquiv
end AK3.SSeven.FreeCap.Switch
