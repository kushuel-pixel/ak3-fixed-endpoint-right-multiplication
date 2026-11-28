import SkipCancellation

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape
open scoped Classical BigOperators
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem keep_constant_on_class (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k)) (a b : ChosenDart p es live k)
    (q : vertexClass s k a=vertexClass s k b) :
    (keepChosen s k e).keep a ↔ (keepChosen s k e).keep b := by
  let R := keepChosen s k e
  have h : (chosenVertex s k).SameCycle a b := Quotient.exact q
  have step (d : ChosenDart p es live k) : R.keep d=R.keep (chosenVertex s k d) :=
    propext (R.keep_vertex d).symm
  exact Iff.of_eq (same_from_step (p:=chosenVertex s k) (f:=R.keep) step h)

theorem card_kept_darts (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k)) [Fintype (Orbits (chosenVertex s k))] :
    Nat.card (KeptDart (keepChosen s k e)) = ∑ v ∈ keptVertexSet s k e,orbitDegree s k v := by
  let R := keepChosen s k e
  let K := keptVertexSet s k e
  let t := fun d : KeptDart R => vertexClass s k d.val
  have count (o : Orbits (chosenVertex s k)) :
      Nat.card (Fiber t o) = if o∈K then orbitDegree s k o else 0 := by
    by_cases ok : o∈K
    · obtain ⟨a,tag,ha⟩ := (Finset.mem_filter.mp ok).2
      have ev : Fiber t o ≃ Fiber (vertexClass s k) o :=
        { toFun := fun d => ⟨d.val.val,d.property⟩
          invFun := fun d => ⟨⟨d.val,(keep_constant_on_class s k e a d.val
            (tag.trans d.property.symm)).mp ha⟩,d.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [ite_eq_left ok]
      exact Nat.card_congr ev
    · have : IsEmpty (Fiber t o) :=
        ⟨fun d => ok (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨d.val.val,d.property,d.val.property⟩⟩)⟩
      simp [ok]
  rw [census t]
  simp only [count]
  change (∑ v, if v∈K then orbitDegree s k v else 0)=∑ v∈K,orbitDegree s k v
  rw [←Finset.sum_filter]
  simp

theorem exact_compressed_counts (s : Live ds p es live) (k : Solid p es)
    (d : ChosenDart p es live k) [Fintype (Orbits (chosenVertex s k))]
    (z : pieceGap p (retained ds es) k=0) :
    let e := vertexClass s k d
    let V := (keptVertexSet s k e).card
    let E := Nat.card (CellEdges p (retained ds es) k)-
      (Finset.univ \ keptVertexSet s k e).card
    let F := Nat.card (Orbits (compressedChosen s k e).forward)
    Nat.card (KeptDart (keepChosen s k e))=2*E ∧ (V:Int)-E+F=2 := by
  let e := vertexClass s k d
  let K := keptVertexSet s k e
  let E := Nat.card (CellEdges p (retained ds es) k)
  let drop := (Finset.univ \ K).card
  have deg := chosen_euler_after_suppression s k e d.val d.property z
  change (∑ v ∈ K,(orbitDegree s k v : Int))=2*((E:Int)-drop) ∧ _ at deg
  have card := card_kept_darts s k e
  have cardI : (Nat.card (KeptDart (keepChosen s k e)) : Int) = 2*((E:Int)-drop) := by
    rw [←deg.1]
    exact_mod_cast card
  have le : drop≤E := by omega
  have F := Nat.card_congr (chosenCompressedFaces s k d)
  change _ = 2*(E-drop) ∧ (K.card:Int)-(E-drop : Nat)+
    Nat.card (Orbits (compressedChosen s k e).forward)=2
  constructor
  · have goalI : (Nat.card (KeptDart (keepChosen s k e)) : Int) = ((2*(E-drop) : Nat) : Int) := by
      rw [Nat.cast_mul,Int.natCast_sub le]
      exact cardI
    exact_mod_cast goalI
  · rw [F,Int.natCast_sub le]
    exact deg.2

#print axioms card_kept_darts
#print axioms exact_compressed_counts
end AK3.SSeven.FreeCap.RawChart
