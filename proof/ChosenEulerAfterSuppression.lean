import StableEdgeCount

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape
open scoped BigOperators Classical
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem two_orbit_count {D : Type} [Finite D] (v : Perm D) (d : D)
    (back : v (v d)=d) (ne : v d≠d) :
    Nat.card (Fiber (fun x : D => (Quotient.mk _ x : Orbits v)) (Quotient.mk _ d))=2 := by
  let G := Fiber (fun x : D => (Quotient.mk _ x : Orbits v)) (Quotient.mk _ d)
  let a : G := ⟨d,rfl⟩
  let b : G := ⟨v d, Quotient.sound (show v.SameCycle d (v d) from ⟨1,by simp⟩).symm⟩
  have distinct : b≠a := fun h => ne (congrArg Subtype.val h)
  let f : Bool → G := fun c => if c then b else a
  have su : Function.Surjective f := by
    intro x
    have h : v.SameCycle d x.val := (Quotient.exact x.property).symm
    obtain ⟨n,_,hn⟩ := h.exists_pow_eq'
    have alt (n : Nat) : (v^n) d=d ∨ (v^n) d=v d := by
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ',Perm.mul_apply]
        rcases ih with h|h
        · exact .inr (congrArg v h)
        · exact .inl ((congrArg v h).trans back)
    rcases alt n with e|e
    · exact ⟨false,Subtype.ext (e.symm.trans hn)⟩
    · exact ⟨true,Subtype.ext (e.symm.trans hn)⟩
  have inj : Function.Injective f := by
    intro a' b' h
    cases a' <;> cases b'
    · rfl
    · exact False.elim (distinct h.symm)
    · exact False.elim (distinct h)
    · rfl
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,su⟩),show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide]

noncomputable def keptVertexSet (s : Live ds p es live)
    (k : Solid p es) (e : Orbits (chosenVertex s k)) [Fintype (Orbits (chosenVertex s k))] :
    Finset (Orbits (chosenVertex s k)) :=
  Finset.univ.filter fun o => ∃ d, vertexClass s k d=o ∧ (keepChosen s k e).keep d

noncomputable def orbitDegree (s : Live ds p es live) (k : Solid p es)
    (o : Orbits (chosenVertex s k)) : Nat :=
  Nat.card (Fiber (vertexClass s k) o)

theorem dropped_degree_two (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k)) [Fintype (Orbits (chosenVertex s k))]
    (o : Orbits (chosenVertex s k)) (h : o∉keptVertexSet s k e) :
    orbitDegree s k o=2 := by
  induction o using Quotient.inductionOn with
  | _ d =>
    have nr : ¬(keepChosen s k e).keep d :=
      fun single=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨d,rfl,single⟩⟩)
    exact two_orbit_count (chosenVertex s k) d ((not_not.mp nr).1) ((not_not.mp nr).2.1)

/-- Exact Euler accounting for this chosen component after its
non-exceptional two-valent vertices are suppressed. -/
theorem chosen_euler_after_suppression (s : Live ds p es live)
    (k : Solid p es) (e : Orbits (chosenVertex s k))
    [Fintype (Orbits (chosenVertex s k))]
    (seed : LiveStable live) (hseed : dartTag p es seed=k)
    (z : pieceGap p (retained ds es) k=0) :
    let kept := keptVertexSet s k e
    let drop := Finset.univ \ kept
    let E := (Nat.card (CellEdges p (retained ds es) k) : Int)
    let F := (Nat.card (Orbits (chosenDarts s k).forward) : Int)
    (∑ v ∈ kept,(orbitDegree s k v : Int))=2*(E-drop.card) ∧
      (kept.card : Int)-(E-drop.card)+F=2 := by
  let kept := keptVertexSet s k e
  let drop := Finset.univ \ kept
  let E := (Nat.card (CellEdges p (retained ds es) k) : Int)
  let F := (Nat.card (Orbits (chosenDarts s k).forward) : Int)
  let deg := fun v => (orbitDegree s k v : Int)
  have count := (census (vertexClass s k)).symm.trans (chosen_edge_twice s k)
  have ec : (∑ v,deg v)=2*E := by
    dsimp only [deg,orbitDegree,E]
    exact_mod_cast count
  have t := suppression_counts kept deg E F ec (fun v hv => by
    change (orbitDegree s k v : Int)=2
    rw [dropped_degree_two s k e v hv]
    rfl)
  have old := exact_chosen_euler s k seed hseed z
  rw [Nat.card_eq_fintype_card] at old
  exact ⟨t.1,t.2.trans old⟩

#print axioms chosen_euler_after_suppression
end AK3.SSeven.FreeCap.RawChart
