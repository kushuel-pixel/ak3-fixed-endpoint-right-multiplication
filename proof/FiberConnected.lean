import FiberOrbits

namespace AK3.SSeven.FreeCap.ComponentCensus
open Equiv BandDeletion
variable {D : Type}

theorem closure_on_fiber {C : Type} (f : D → C) (r : D → D → Prop)
    (constant : ∀ {a b}, r a b → f a=f b) (k : C)
    {x y : D} (h : Relation.EqvGen r x y) :
    ∀ (a : f x=k) (b : f y=k),
      Relation.EqvGen (fun s t : Fiber f k => r s.val t.val) ⟨x,a⟩ ⟨y,b⟩ := by
  have same {s t : D} (e : Relation.EqvGen r s t) : f s=f t :=
    closure_respects (fun h => constant h) e
  induction h with
  | rel _ _ e => intro a b; exact .rel _ _ e
  | refl => intro a b; exact .refl _
  | symm _ _ _ ih => intro a b; exact .symm _ _ (ih b a)
  | trans _ _ _ hx _ ix iy =>
    intro a b
    have m := (same hx).symm.trans a
    exact .trans _ _ _ (ix a m) (iy m b)

/-- No path is lost by restricting the component to its own actual
slots. Every original step has both endpoints in the same class. -/
theorem fiber_connected (p : Perm D) (tr : List (D×D)) (k : Components p tr)
    (x y : Fiber (cls p tr) k) :
    Relation.EqvGen (fun s t : Fiber (cls p tr) k => link p tr s.val t.val) x y := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  have h : Relation.EqvGen (link p tr) a b := Quotient.exact (ha.trans hb.symm)
  exact closure_on_fiber (cls p tr) (link p tr)
    (fun e => Quotient.sound (comp_link p tr e)) k h ha hb

#print axioms fiber_connected
end AK3.SSeven.FreeCap.ComponentCensus
