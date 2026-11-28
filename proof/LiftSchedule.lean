import DoubleBoundary

namespace AK3.SSeven.FreeCap.BandOverlay
open Equiv Switch CapSchedule SewnCount

variable {B I : Type}

def read (lb : B → Letter) (li : I → Letter) : ((B×Bool)⊕I) → Letter
  | .inl d => lb d.1
  | .inr i => li i

def bandPorts (trace : List (B×B)) : List (((B×Bool)⊕I) × ((B×Bool)⊕I)) :=
  trace.map fun (a,b) => (port a,port b)

theorem trace_lift [DecidableEq B] [DecidableEq I] [Finite B]
    (q : Perm I) (lb : B → Letter) (li : I → Letter)
    {p r : Perm B} {trace : List (B×B)} (h : Safe lb p r trace) :
    Safe (read lb li) (overlay p q) (overlay r q) (bandPorts trace) := by
  induction h with
  | done => exact .done _
  | @attach p r a b xs ne face inv c ih =>
    refine .attach ?_ (overlay_port_reaches p q face) inv ?_
    · intro e
      exact ne (congrArg Prod.fst (Sum.inl.inj e))
    · rwa [overlay_switch]

theorem trace_count [DecidableEq B] [DecidableEq I] [Finite B] [Finite I]
    (q : Perm I) (lb : B → Letter) {p r : Perm B} {trace : List (B×B)}
    (h : Safe lb p r trace) :
    Nat.card (Orbits (overlay r q)) = Nat.card (Orbits (overlay p q)) + trace.length := by
  let li : I → Letter := fun _ => c
  simpa only [bandPorts,List.length_map] using (trace_lift q lb li h).count

/-- The operation attaches only to extra ports. Each original inner
dart has precisely the same successor throughout the lifted trace. -/
theorem trace_keeps_inner [DecidableEq B] [DecidableEq I] [Finite B]
    (q : Perm I) (lb : B → Letter) {p r : Perm B} {trace : List (B×B)}
    (_h : Safe lb p r trace) :
    ∀ i : I, overlay r q (.inr i) = overlay p q (.inr i) := by
  intro i
  rfl

#print axioms trace_lift
#print axioms trace_count
#print axioms trace_keeps_inner
end AK3.SSeven.FreeCap.BandOverlay
