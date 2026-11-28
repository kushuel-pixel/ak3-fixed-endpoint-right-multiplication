import LiteralCorners

namespace AK3.SSeven.FreeCap.LiteralCorners
open Equiv SewnCount SlotPrune BandDeletion CapSchedule BandOverlay Surgery CoeffErasure FaceRegions Incidence
open AK3.SSeven.FreeCap.Region (chargeAt projectCharges)
variable {D : Type} [Finite D] (p : Perm D) (K : D → Prop)

abbrev Destination := (Subtype K) ⊕ Lost p K

def destBoundary : Destination p K → Orbits p
  | .inl x => rep p x.val
  | .inr o => o.val

def seen (x : D) : Prop := ∃ n : Nat, K ((p^n) x)

noncomputable def route (x : D) : Destination p K := by
  classical
  exact if h : seen p K x then
    .inl ⟨(p^Nat.find h) x,Nat.find_spec h⟩
  else .inr ⟨rep p x,(miss_iff p K).mp (fun n k => h ⟨n,k⟩)⟩

theorem route_same (x : D) : destBoundary p K (route p K x)=rep p x := by
  classical
  unfold route
  split
  · rename_i h
    apply Quotient.sound
    exact (show p.SameCycle x ((p^Nat.find h) x) from ⟨Nat.find h,by rw [zpow_natCast]⟩).symm
  · rfl

open scoped Classical in
theorem route_first {x : D} (h : seen p K x) :
    route p K x = .inl ⟨(p^Nat.find h) x,Nat.find_spec h⟩ ∧
    ∀ n : Nat, n<Nat.find h → ¬K ((p^n) x) := by
  classical
  refine ⟨by simp [route,h],?_⟩
  intro n lt y
  exact Nat.not_le_of_lt lt (Nat.find_min' h y)

theorem projectCompose {X Y Z A : Type} (f : X → Y) (g : Y → Z) (es : List (X×A)) :
    projectCharges g (projectCharges f es)=projectCharges (g ∘ f) es := by
  simp only [projectCharges,List.map_map,Function.comp_def]

theorem route_events {A : Type} (es : List (D×A)) :
    projectCharges (destBoundary p K) (projectCharges (route p K) es) =
      projectCharges (rep p) es := by
  rw [projectCompose]
  apply congrArg (fun f => projectCharges f es)
  funext x
  exact route_same p K x

open ComponentCensus ScaffoldBands in
noncomputable def stablePort (ds : List Cell) (tr : List (BPair ds)) (x : Augmented ds) : Prop :=
  x ∈ used (StableSides ds tr)

noncomputable def rawEvents (ds : List Cell) (tr : List (BPair ds)) :
    List (Augmented ds × ZMod 5) :=
  (.inr (start (exceptionFace ds)),1) ::
    (dropCoeff ds tr).flatMap (fun e =>
      [(port e.1,residue (readOuter ds e.1)),(port e.2,residue (readOuter ds e.2))])

theorem rawEvents_exact (ds : List Cell) (tr : List (BPair ds)) :
    projectCharges (rep (keptFaces ds tr)) (rawEvents ds tr)=boundaryEvents ds tr := by
  unfold projectCharges rawEvents boundaryEvents
  rw [List.map_cons,List.map_flatMap]
  rfl

noncomputable def cornerEvents (ds : List Cell) (tr : List (BPair ds)) :
    List (Destination (keptFaces ds tr) (stablePort ds tr) × ZMod 5) :=
  projectCharges (route (keptFaces ds tr) (stablePort ds tr)) (rawEvents ds tr)

/-- In a boundary that meets a stable port, event occurrences are moved to
their next stable corner. Boundaries with no stable port remain as separate
tags, so no residue is lost by an unjustified suppression. -/
theorem cornerEvents_exact (ds : List Cell) (tr : List (BPair ds)) :
    projectCharges (destBoundary (keptFaces ds tr) (stablePort ds tr)) (cornerEvents ds tr)
      = boundaryEvents ds tr :=
  (route_events _ _ _).trans (rawEvents_exact ds tr)

#print axioms route_first
#print axioms route_events
#print axioms cornerEvents_exact
end AK3.SSeven.FreeCap.LiteralCorners
