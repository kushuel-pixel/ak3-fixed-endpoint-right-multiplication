import RawChartVerified

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open Curvature hiding tape

theorem slot_port {ds : List Cell} (f : FaceId ds) (u : Slot f) (i : Sheet) (s : Bool)
    (m : rowMark f=some (i,s)) (st : stable ⟨f,u⟩) :
    PortData i s u.val := by
  have eq := rowMark_exact f i s m
  apply port_data
  · rw [←eq,width]; exact u.isLt
  · have rd := physical_read f u.val
    rw [physical_slot,eq] at rd
    rw [←rd]
    exact decide_eq_true st

def rawMark {ds : List Cell} (f : FaceId ds) : Sheet × Bool :=
  (rowMark f).getD (0,false)

theorem rawMark_spec {ds : List Cell} (f : FaceId ds) (u : Slot f)
    (st : stable ⟨f,u⟩) : rowMark f=some (rawMark f) := by
  obtain ⟨i,s,e⟩ := stable_row_marked f u st
  simp [rawMark,e]

def chartRead {ds : List Cell} (j : Place ds) : Corner :=
  readAt (rawMark j.1).1 (rawMark j.1).2 j.2.val

def chartNext {ds : List Cell} (j : Place ds) : Place ds :=
  ⟨j.1,atSlot j.1 (next (rawMark j.1).1 (rawMark j.1).2 j.2.val)⟩

theorem chart_data {ds : List Cell} (a : Place ds) (st : stable a) :
    supportedCorner (chartRead a) ∧ stable (chartNext a) ∧
    chartRead (chartNext a)=advanceCorner (chartRead a) 1 ∧
    (↑(turnPower (chartRead a) 0) : ZMod 5)=beforeMass a.1 a.2 ∧
    factorAt (chartRead a)=some (signFactor (Anchored.read a)) := by
  rcases a with ⟨f,u⟩
  let m := rawMark f
  have eq : rowMark f=some m := rawMark_spec f u st
  have wr := rowMark_exact f m.1 m.2 eq
  have data := slot_port f u m.1 m.2 eq st
  have dn := data.next_bound
  let n := next m.1 m.2 u.val
  have ln : n < ((Blocks ds)[f.val]).length := by
    rw [←width,wr]
    exact dn
  have nd : (atSlot f n).val=n := Nat.mod_eq_of_lt ln
  have sd : stable (⟨f,atSlot f n⟩ : Place ds) := by
    unfold stable
    rw [physical_read,wr]
    exact of_decide_eq_true data.next_stable
  have rd := physical_read f u.val
  rw [physical_slot,wr] at rd
  refine ⟨data.supported,sd,?_,?_,?_⟩
  · change readAt m.1 m.2 (atSlot f n).val=advanceCorner (readAt m.1 m.2 u.val) 1
    rw [nd]
    exact data.step
  · change (↑(turnPower (readAt m.1 m.2 u.val) 0) : ZMod 5)=
      CoeffErasure.wordResidue (beforeTape (rowWord f) u.val)
    rw [wr]
    exact data.coefficient
  · change factorAt (readAt m.1 m.2 u.val)=some (signFactor (Anchored.read ⟨f,u⟩))
    rw [rd]
    exact data.factor

/-- A reverse chart match across an actual stable band and one signed
face step would force exactly the literal reflected side excluded by
the minimum-diagram theorem. -/
theorem chart_reduced_at_band {ds : List Cell} {es : BandList ds}
    {live : FaceId ds → Prop} (min : NoLiteralDipole es live)
    (a b : Place ds) (la : live a.1) (lb : live b.1)
    (sa : stable a) (sb : stable b)
    (paired : bandPerm es (.inr a)=.inr b) :
    chartRead a≠reverseRay (chartRead (chartNext b)) := by
  intro same
  rcases a with ⟨f,u⟩
  rcases b with ⟨g,v⟩
  let m := rawMark f
  let n := rawMark g
  have fm : rowMark f=some m := rawMark_spec f u sa
  have gm : rowMark g=some n := rawMark_spec g v sb
  have a := slot_port f u m.1 m.2 fm sa
  have b := slot_port g v n.1 n.2 gm sb
  have ln : next n.1 n.2 v.val<((Blocks ds)[g.val]).length := by
    exact b.next_bound.trans_eq ((congrArg List.length (rowMark_exact g n.1 n.2 gm)).symm.trans (width g))
  change readAt m.1 m.2 u.val=reverseRay (readAt n.1 n.2 (atSlot g (next n.1 n.2 v.val)).val) at same
  have nd : (atSlot g (next n.1 n.2 v.val)).val=next n.1 n.2 v.val := Nat.mod_eq_of_lt ln
  rw [nd] at same
  obtain ⟨sh,sg,j⟩ := inverse_chart_forces_raw_reflection a b same
  have hf := rowMark_exact f m.1 m.2 fm
  have hg := rowMark_exact g n.1 n.2 gm
  rw [←sh,sg] at hg
  have reflected : reverseSlot f g u=v := by
    rw [reverseSlot,hf,←j,physical_slot]
  have h := min f g u m.1 m.2 la lb hf hg
  apply h
  simpa only [sideF,sideG,reflected] using paired

#print axioms chart_data
#print axioms chart_reduced_at_band
end AK3.SSeven.FreeCap.RawChart
