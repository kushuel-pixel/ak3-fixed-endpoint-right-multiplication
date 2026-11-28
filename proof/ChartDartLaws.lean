import ActualStableDarts

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem chart_read_inj_row {a b : Place ds} (sa : stable a) (sb : stable b)
    (row : a.1=b.1) (h : chartRead a=chartRead b) : a=b := by
  rcases a with ⟨f,u⟩
  rcases b with ⟨g,v⟩
  change f=g at row
  subst g
  let m := rawMark f
  have i := slot_port f u m.1 m.2 (rawMark_spec f u sa) sa
  have j := slot_port f v m.1 m.2 (rawMark_spec f v sb) sb
  have e : u=v := Fin.ext (readAt_inj i j h)
  subst v
  rfl

theorem chart_full_turn (c : Corner) (ok : supportedCorner c) :
    advanceCorner c (faceSize c)=c := by
  obtain ⟨f,j,b⟩ := c
  have h : j<(relator f).length := ok
  cases b
  · simp [advanceCorner,turnPos,faceSize,Nat.mod_eq_of_lt h]
  · simp [advanceCorner,turnPos,faceSize,Nat.mod_eq_of_lt h]

theorem along_keeps_row (s : Live ds p es live) (d : LiveStable live) (n : Nat) :
    (alongDarts (actualDarts s) d n).val.1=d.val.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alongDarts_succ]
    exact ih

theorem along_reads (s : Live ds p es live) (d : LiveStable live) (n : Nat) :
    chartRead (alongDarts (actualDarts s) d n).val=advanceCorner (chartRead d.val) n := by
  induction n with
  | zero => exact (advance_zero (chart_data d.val d.property.2).1).symm
  | succ n ih => rw [alongDarts_succ,dart_chart_step s,ih,advance_succ]

theorem dart_chart_period (s : Live ds p es live) (d : LiveStable live) :
    alongDarts (actualDarts s) d (faceSize (chartRead d.val))=d := by
  let n := faceSize (chartRead d.val)
  apply Subtype.ext
  exact chart_read_inj_row (alongDarts (actualDarts s) d n).property.2 d.property.2
    (along_keeps_row s d n) ((along_reads s d n).trans
      (chart_full_turn _ (chart_data d.val d.property.2).1))

theorem dart_chart_opposite_factor (s : Live ds p es live) (d : LiveStable live) :
    factorAt (chartRead ((actualDarts s).opposite d).val)=
      (factorAt (chartRead d.val)).map flipFactor :=
  (chart_band_factors s d.val (stableMate s d).val d.property.1 d.property.2
    (stableMate_eq s d)).2.2

#print axioms dart_chart_period
#print axioms dart_chart_opposite_factor
end AK3.SSeven.FreeCap.RawChart
