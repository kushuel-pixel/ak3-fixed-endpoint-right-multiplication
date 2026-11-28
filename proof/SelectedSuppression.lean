import SelectedMap

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiteralMirror LiveBoundary
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

noncomputable abbrev vertexClass (s : Live ds p es live) (k : Solid p es) (d : ChosenDart p es live k) :
    Orbits (chosenVertex s k) := Quotient.mk _ d

theorem vertex_class_step (s : Live ds p es live) (k : Solid p es)
    (d : ChosenDart p es live k) :
    vertexClass s k ((chosenDarts s k).vertex d)=vertexClass s k d := by
  apply Quotient.sound
  exact (show (chosenVertex s k).SameCycle d (chosenVertex s k d) from ⟨1,by simp⟩).symm

def removable (s : Live ds p es live) (k : Solid p es)
    (exception : Orbits (chosenVertex s k)) (d : ChosenDart p es live k) : Prop :=
  let v := (chosenDarts s k).vertex
  v (v d)=d ∧ v d≠d ∧ vertexClass s k d≠exception

theorem removable_step (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k)) (d : ChosenDart p es live k) :
    removable s k e ((chosenDarts s k).vertex d) ↔ removable s k e d := by
  let v := (chosenDarts s k).vertex
  have inj := (chosenDarts s k).vertex_inj
  unfold removable
  simp only [vertex_class_step]
  constructor
  · intro h
    exact ⟨inj h.1,fun eq=>h.2.1 (congrArg v eq),h.2.2⟩
  · intro h
    exact ⟨congrArg v h.1,fun eq=>h.2.1 (inj eq),h.2.2⟩

def keepChosen (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k)) : Retains (chosenDarts s k) where
  keep d := ¬removable s k e d
  keep_vertex d := not_congr (removable_step s k e d)
  skip_two _ h := (not_not.mp h).1
  skip_ne _ h := (not_not.mp h).2.1

theorem keep_exception (s : Live ds p es live) (k : Solid p es) (a : ChosenDart p es live k) :
    (keepChosen s k (vertexClass s k a)).keep a :=
  fun h=>h.2.2 rfl

noncomputable def compressedChosen (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k)) : DartPerms (KeptDart (keepChosen s k e)) :=
  (finiteFirstReturns (keepChosen s k e)).compressed

theorem compressed_keeps_vertex (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k)) (a : KeptDart (keepChosen s k e)) :
    ((compressedChosen s k e).vertex a).val=(chosenDarts s k).vertex a.val := by
  unfold compressedChosen
  rw [FirstReturns.compressed_vertex]
  rfl

#print axioms keepChosen
#print axioms compressed_keeps_vertex
end AK3.SSeven.FreeCap.RawChart
