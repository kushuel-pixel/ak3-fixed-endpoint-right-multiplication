import SelectedMap
import OrbitBalance

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open scoped Classical
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

abbrev stableLocalKeep (p : Perm (Augmented ds)) (es : BandList ds)
    (k : Solid p es) (live : FaceId ds → Prop) (a : CellPorts p (retained ds es) k) :=
  LiveKeep live a.val

theorem selected_no_face_miss (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hseed : dartTag p es seed=k)
    (a : CellPorts p (retained ds es) k) :
    ¬Miss (faces p (retained ds es)) (LiveKeep live) a.val := by
  intro miss
  have exactB : fTag p (retained ds es) (Quotient.mk _ a.val : Rim p es)=k := a.property
  obtain ⟨q,hq⟩ := selected_rim_hits s k seed hseed _ exactB
  exact ((miss_iff _ _).mp miss) ⟨keepEquiv live q,hq⟩

theorem selected_no_rotation_miss (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hseed : dartTag p es seed=k)
    (a : CellPorts p (retained ds es) k) :
    ¬Miss p (LiveKeep live) a.val := by
  intro miss
  exact selected_no_face_miss s k seed hseed a
    ((misses_same p (bandPerm (retained ds es)) (LiveKeep live)
      (fun x hx => unused_band _ _ (fun h => hx (retained_used_keep s x h)))).mp miss)

section Count
variable {D C : Type} [Finite D] (t : Perm D) (f : D → C) (k : C) (keep : D → Prop)
  (stay : ∀ d, f (t d)=f d)

omit [Finite D] in
theorem all_fiber_orbits_hit
    (hit : ∀ a : Fiber f k, ¬Miss t keep a.val) :
    ∀ a : Orbits (fiberPerm t f stay k),
      Hits (fiberPerm t f stay k) (fun b => keep b.val) a := by
  intro a
  induction a using Quotient.inductionOn with
  | _ a =>
    have existence : ∃ n, keep ((t^n) a.val) := by
      by_contra! h
      exact hit a h
    obtain ⟨n,hn⟩ := existence
    let b := ((fiberPerm t f stay k)^n) a
    have val : b.val=(t^n) a.val := by
      dsimp only [b]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ' (fiberPerm t f stay k),pow_succ' t,Perm.mul_apply,Perm.mul_apply]
        exact congrArg t ih
    refine ⟨⟨b,val.symm ▸ hn⟩,Quotient.sound ?_⟩
    exact (show (fiberPerm t f stay k).SameCycle a b from ⟨n,by rw [zpow_natCast]⟩).symm

theorem pruned_fiber_count
    (hit : ∀ a : Fiber f k, ¬Miss t keep a.val) :
    Nat.card (Orbits (prune (fiberPerm t f stay k) (fun b => keep b.val))) =
      Nat.card (Orbits (fiberPerm t f stay k)) := by
  have all := all_fiber_orbits_hit t f k keep stay hit
  have e := orbit_card_split (fiberPerm t f stay k) (fun b => keep b.val)
  let : IsEmpty (Lost (fiberPerm t f stay k) (fun b => keep b.val)) :=
    ⟨fun a => a.property (all a.val)⟩
  simpa using e.symm
end Count

/-- For the chosen component, forgetting the coefficient slots leaves
the exact local Euler equation on stable first-return cycles. -/
theorem selected_stable_euler (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hseed : dartTag p es seed=k)
    (z : pieceGap p (retained ds es) k=0) :
    (Nat.card (Orbits (prune (localF p (retained ds es) k) (stableLocalKeep p es k live))) : Int) -
      Nat.card (Fiber (eTag p (retained ds es)) k) +
      Nat.card (Orbits (prune (localV p (retained ds es) k) (stableLocalKeep p es k live)))=2 := by
  have ef := pruned_fiber_count (faces p (retained ds es)) (cls p (retained ds es)) k
    (LiveKeep live) (face_stays p (retained ds es)) (selected_no_face_miss s k seed hseed)
  have ev := pruned_fiber_count p (cls p (retained ds es)) k (LiveKeep live)
    (fun a => (cls_rot p (retained ds es) a).symm) (selected_no_rotation_miss s k seed hseed)
  change Nat.card (Orbits (prune (localF p (retained ds es) k) (stableLocalKeep p es k live))) =
    Nat.card (Orbits (localF p (retained ds es) k)) at ef
  change Nat.card (Orbits (prune (localV p (retained ds es) k) (stableLocalKeep p es k live))) =
    Nat.card (Orbits (localV p (retained ds es) k)) at ev
  rw [ef,ev,local_f_count,local_v_count]
  unfold pieceGap at z
  omega

#print axioms selected_stable_euler
end AK3.SSeven.FreeCap.RawChart
