import BandOpposite

namespace AK3.SSeven.FreeCap.BandDeletion
open Equiv Switch SewnCount BandOverlay
variable {D : Type}

def link (rot : Perm D) (tr : List (D×D)) (a b : D) : Prop :=
  b=rot a ∨ (a,b) ∈ tr

def comp (rot : Perm D) (tr : List (D×D)) : Setoid D :=
  Relation.EqvGen.setoid (link rot tr)

abbrev cls (rot : Perm D) (tr : List (D×D)) (a : D) : Quotient (comp rot tr) :=
  Quotient.mk _ a

theorem comp_link (rot : Perm D) (tr : List (D×D)) {a b : D}
    (h : link rot tr a b) : (comp rot tr).r a b :=
  Relation.EqvGen.rel _ _ h

theorem cls_rot (rot : Perm D) (tr : List (D×D)) (a : D) :
    cls rot tr a=cls rot tr (rot a) :=
  Quotient.sound (comp_link rot tr (.inl rfl))

theorem cls_band (rot : Perm D) (tr : List (D×D)) {a b : D} (h : (a,b)∈tr) :
    cls rot tr a=cls rot tr b :=
  Quotient.sound (comp_link rot tr (.inr h))

theorem cls_product [DecidableEq D] (rot : Perm D) (tr k : List (D×D))
    (sub : ∀ e ∈ k, e ∈ tr) (a : D) :
    cls rot tr (bandPerm k a) = cls rot tr a := by
  induction k with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have xy := cls_band rot tr (sub _ (List.mem_cons_self))
    have fixed := swap_respects_value xy (bandPerm es a)
    change cls rot tr (swap x y (bandPerm es a))=_
    exact fixed.trans (ih (fun p m => sub p (List.mem_cons_of_mem _ m)))

def faces [DecidableEq D] (rot : Perm D) (tr : List (D×D)) : Perm D :=
  rot * bandPerm tr

theorem face_within [DecidableEq D] [Finite D] (rot : Perm D) (tr : List (D×D)) {a b : D} :
    (faces rot tr).SameCycle a b → (comp rot tr).r a b := by
  intro h
  apply Quotient.exact
  apply same_from_step _ h
  intro d
  change cls rot tr d=cls rot tr (rot (bandPerm tr d))
  exact (cls_product rot tr tr (fun _ h => h) d).symm.trans (cls_rot rot tr _)

theorem faces_snoc [DecidableEq D] (rot : Perm D) (tr : List (D×D)) (a b : D) :
    faces rot (tr++[(a,b)]) = twist (faces rot tr) a b := by
  simp [faces,twist,bandPerm,mul_assoc]

#print axioms face_within
#print axioms faces_snoc
end AK3.SSeven.FreeCap.BandDeletion
