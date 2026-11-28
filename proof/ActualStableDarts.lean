import ActualChartStep

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

def faceNext (d : LiveStable live) : LiveStable live :=
  ⟨chartNext d.val,d.property.1,(chart_data d.val d.property.2).2.1⟩

theorem chart_next_idx {f : FaceId ds} (u : Slot f) (st : stable ⟨f,u⟩) :
    (chartNext (⟨f,u⟩ : Place ds)).2.val=next (rawMark f).1 (rawMark f).2 u.val := by
  let m := rawMark f
  have eq : rowMark f=some m := rawMark_spec f u st
  have h := (slot_port f u m.1 m.2 eq st).next_bound
  have ln := (congrArg List.length (rowMark_exact f m.1 m.2 eq)).symm.trans (width f)
  exact Nat.mod_eq_of_lt (h.trans_eq ln)

theorem faceNext_inj : Function.Injective (@faceNext ds live) := by
  intro a b eq
  rcases a with ⟨⟨f,u⟩,lf,su⟩
  rcases b with ⟨⟨g,v⟩,lg,sv⟩
  have rows := congrArg (fun d : LiveStable live => d.val.1) eq
  change f=g at rows
  subst g
  have raw := congrArg (fun d : LiveStable live => d.val.2.val) eq
  change (chartNext (⟨f,u⟩ : Place ds)).2.val=(chartNext (⟨f,v⟩ : Place ds)).2.val at raw
  rw [chart_next_idx u su,chart_next_idx v sv] at raw
  let m := rawMark f
  have eqU := (slot_port f u m.1 m.2 (rawMark_spec f u su) su).prev_next
  have eqV := (slot_port f v m.1 m.2 (rawMark_spec f v sv) sv).prev_next
  have same := eqU.symm.trans ((congrArg (prev m.1 m.2) raw).trans eqV)
  have ss : u=v := Fin.ext same
  subst v
  rfl

theorem stable_partner (s : Live ds p es live) (d : LiveStable live) :
    ∃ q : LiveStable live, bandPerm es (.inr d.val)=.inr q.val := by
  obtain ⟨j,m,_,_⟩ := mate_exists s d.val d.property.1
  obtain ⟨lj,sj,_⟩ := chart_band_factors s d.val j d.property.1 d.property.2 m
  exact ⟨⟨j,lj,sj⟩,m⟩

noncomputable def stableMate (s : Live ds p es live) (d : LiveStable live) : LiveStable live :=
  Classical.choose (stable_partner s d)

theorem stableMate_eq (s : Live ds p es live) (d : LiveStable live) :
    bandPerm es (.inr d.val)=.inr (stableMate s d).val :=
  Classical.choose_spec (stable_partner s d)

theorem stableMate_inv (s : Live ds p es live) : Function.Involutive (stableMate s) := by
  intro d
  apply Subtype.ext
  have e := band_invol es s.matching (Sum.inr d.val)
  rw [stableMate_eq s d,stableMate_eq s (stableMate s d)] at e
  exact Sum.inr.inj e

theorem stableMate_distinct (s : Live ds p es live) (d : LiveStable live) : stableMate s d≠d := by
  intro h
  have e := stableMate_eq s d
  rw [h] at e
  have q := s.signed (.inr d.val) ((s.inner d.val).mpr d.property.1)
  rw [e] at q
  have h := congrArg Prod.snd q
  change (Anchored.read d.val).2 = !(Anchored.read d.val).2 at h
  cases hb : (Anchored.read d.val).2 <;> simp [hb] at h

noncomputable def actualDarts (s : Live ds p es live) : DartPerms (LiveStable live) where
  opposite := ⟨stableMate s,stableMate s,stableMate_inv s,stableMate_inv s⟩
  forward := Equiv.ofBijective faceNext ⟨faceNext_inj, Finite.surjective_of_injective faceNext_inj⟩
  opp_invol := stableMate_inv s
  opp_distinct := stableMate_distinct s

theorem dart_chart_step (s : Live ds p es live) (d : LiveStable live) :
    chartRead ((actualDarts s).forward d).val=advanceCorner (chartRead d.val) 1 :=
  (chart_data d.val d.property.2).2.2.1

theorem dart_chart_reduced (s : Live ds p es live) (min : NoLiteralDipole es live)
    (d : LiveStable live) :
    chartRead d.val≠reverseRay (chartRead ((actualDarts s).vertex d).val) := by
  let q := stableMate s d
  exact chart_reduced_at_band min d.val q.val d.property.1 q.property.1 d.property.2 q.property.2
    (stableMate_eq s d)

#print axioms actualDarts
#print axioms dart_chart_step
#print axioms dart_chart_reduced
end AK3.SSeven.FreeCap.RawChart
