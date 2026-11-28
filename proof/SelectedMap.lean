import SelectedRims
import FiberMate
import ChartDartLaws

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open SeamBoundary (retained)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

abbrev dartTag (p : Perm (Augmented ds)) (es : BandList ds) (d : LiveStable live) : Solid p es :=
  cls p (retained ds es) (.inr d.val)

abbrev ChosenDart (p : Perm (Augmented ds)) (es : BandList ds) (live : FaceId ds → Prop)
    (k : Solid p es) := Fiber (@dartTag ds live p es) k

theorem forward_tag (s : Live ds p es live) (d : LiveStable live) :
    dartTag p es ((actualDarts s).forward d)=dartTag p es d := by
  let n := distanceAfter (rowWord d.val.1) d.val.2.val
  have h := (chart_next_actual s d.val d.property.1 d.property.2).2.2.1
  change cls p (retained ds es) (.inr (chartNext d.val))=cls p (retained ds es) (.inr d.val)
  rw [←h]
  exact (same_from_step (cls_rot p (retained ds es))
    (show p.SameCycle (.inr d.val) ((p^n) (.inr d.val)) from ⟨n,by rw [zpow_natCast]⟩)).symm

theorem opposite_tag (s : Live ds p es live) (d : LiveStable live) :
    dartTag p es ((actualDarts s).opposite d)=dartTag p es d := by
  change cls p (retained ds es) (.inr (stableMate s d).val)=_
  rw [←stableMate_eq s d,←stable_retained_partner s d]
  exact edges_stay _ _ _

noncomputable def chosenDarts (s : Live ds p es live) (k : Solid p es) :
    DartPerms (ChosenDart p es live k) where
  forward := fiberPerm (actualDarts s).forward (dartTag p es) (forward_tag s) k
  opposite := fiberPerm (actualDarts s).opposite (dartTag p es) (opposite_tag s) k
  opp_invol d := Subtype.ext ((actualDarts s).opp_invol d.val)
  opp_distinct d eq := (actualDarts s).opp_distinct d.val (congrArg Subtype.val eq)

theorem chosen_chart_reduced (s : Live ds p es live) (h : NoLiteralDipole es live)
    (k : Solid p es) (d : ChosenDart p es live k) :
    chartRead d.val.val ≠ reverseRay (chartRead ((chosenDarts s k).vertex d).val.val) :=
  dart_chart_reduced s h d.val

theorem chosen_chart_step (s : Live ds p es live) (k : Solid p es)
    (d : ChosenDart p es live k) :
    chartRead ((chosenDarts s k).forward d).val.val=advanceCorner (chartRead d.val.val) 1 :=
  dart_chart_step s d.val

theorem chosen_chart_opp_factor (s : Live ds p es live) (k : Solid p es)
    (d : ChosenDart p es live k) :
    factorAt (chartRead ((chosenDarts s k).opposite d).val.val)=
      (factorAt (chartRead d.val.val)).map flipFactor :=
  dart_chart_opposite_factor s d.val

theorem chosen_along (s : Live ds p es live) (k : Solid p es)
    (d : ChosenDart p es live k) (n : Nat) :
    (alongDarts (chosenDarts s k) d n).val=alongDarts (actualDarts s) d.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alongDarts_succ,alongDarts_succ]
    change (actualDarts s).forward (alongDarts (chosenDarts s k) d n).val=_
    rw [ih]

theorem chosen_chart_period (s : Live ds p es live) (k : Solid p es)
    (d : ChosenDart p es live k) :
    alongDarts (chosenDarts s k) d (faceSize (chartRead d.val.val))=d := by
  apply Subtype.ext
  rw [chosen_along]
  exact dart_chart_period s d.val

noncomputable def chosenVertex (s : Live ds p es live) (k : Solid p es) :=
  (chosenDarts s k).forward*(chosenDarts s k).opposite

theorem chosen_vertex_tag (s : Live ds p es live) (a : LiveStable live) :
    dartTag p es (vertexPerm s a)=dartTag p es a :=
  (forward_tag s _).trans (opposite_tag s _)

theorem chosen_vertices_count (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hseed : dartTag p es seed=k) :
    Nat.card (Orbits (chosenVertex s k))=Nat.card (Fiber (fTag p (retained ds es)) k) := by
  have eq : chosenVertex s k = fiberPerm (vertexPerm s) (dartTag p es) (chosen_vertex_tag s) k := by
    apply Equiv.ext
    intro a
    exact Subtype.ext rfl
  rw [eq]
  let e := orbitFiberEquiv (vertexPerm s) (dartTag p es) (chosen_vertex_tag s) k
  have tag (o : Orbits (vertexPerm s)) :
      tagOrbit (vertexPerm s) (dartTag p es) (chosen_vertex_tag s) o =
        fTag p (retained ds es) (rimFromVertex s o) := by
    induction o using Quotient.inductionOn with
    | _ d => rfl
  have v : tagOrbit (vertexPerm s) (dartTag p es) (chosen_vertex_tag s) =
      fTag p (retained ds es) ∘ rimFromVertex s := funext tag
  have h := Nat.card_congr e
  rw [v] at h
  exact h.trans (Nat.card_congr (selectedVertexRimEquiv s k seed hseed))

#print axioms chosen_chart_reduced
#print axioms chosen_chart_period
#print axioms chosen_vertices_count
end AK3.SSeven.FreeCap.RawChart
