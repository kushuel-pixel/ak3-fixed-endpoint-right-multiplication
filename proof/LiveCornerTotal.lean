import CoeffRouteBinding
import CoeffCheck0
import CoeffCheck1
import CoeffCheck2
import CoeffCheck3
import CoeffCheck4
import CoeffCheck5
import CoeffCheck6

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open scoped Classical BigOperators

theorem checked_ledger : LedgerChecked := by
  intro i s
  fin_cases i
  · exact coeff_check0 s
  · exact coeff_check1 s
  · exact coeff_check2 s
  · exact coeff_check3 s
  · exact coeff_check4 s
  · exact coeff_check5 s
  · exact coeff_check6 s

theorem actual_corner_weight {ds : List Cell} {live : FaceId ds → Prop}
    (q : LiveStable live) : cornerWeight live q=beforeMass q.val.1 q.val.2 := by
  rcases q with ⟨⟨f,u⟩,lf,st⟩
  let q : LiveStable live := ⟨⟨f,u⟩,lf,st⟩
  obtain ⟨i,s,mark⟩ := stable_row_marked f u st
  let w := faceWord i s
  have wr := rowMark_exact f i s mark
  have equalWidth : w.length = ((Blocks ds)[f.val]).length :=
    (congrArg List.length wr).symm.trans (width f)
  have rs : rowHasStable f := ⟨u,st⟩
  have eq : cornerWeight live q =
      ∑ j : Slot f, if firstCorner live ⟨f,j⟩=some q then liveUnit live ⟨f,j⟩ else 0 := by
    unfold cornerWeight
    rw [Fintype.sum_sigma,Finset.sum_eq_single f]
    · intro a _ na
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right]
      intro e
      exact na (firstCorner_row ⟨a,j⟩ q e)
    · simp
  have sumEq :
      (∑ j : Slot f, if firstCorner live ⟨f,j⟩=some q then liveUnit live ⟨f,j⟩ else 0) =
      routedSum w u.val := by
    unfold routedSum
    apply Fintype.sum_equiv (finCongr equalWidth.symm)
    intro j
    change (if firstCorner live ⟨f,j⟩=some q then liveUnit live ⟨f,j⟩ else 0) =
      (if isT (letter w j.val)=false ∧ coefficientRoute w j.val=u.val then
        CoeffErasure.residue (letter w j.val) else 0)
    have lab := physical_read f j.val
    rw [physical_slot,wr] at lab
    by_cases hj : stable ⟨f,j⟩
    · have hj' : isT (letter w j.val)=true := by rw [←lab]; exact decide_eq_true hj
      simp [firstCorner,hj,hj']
    · have hj' : isT (letter w j.val)=false := by rw [←lab]; exact decide_eq_false hj
      obtain ⟨r,hr,loc⟩ := raw_first_corner checked_ledger live f j lf hj i s mark rs
      have rr : (coefficientRoute w j.val) < ((Blocks ds)[f.val]).length :=
        (Nat.mod_lt _ (show 0<w.length from equalWidth.symm ▸ face_nonempty f)).trans_eq equalWidth
      have raw : (atSlot f (coefficientRoute w j.val)).val=coefficientRoute w j.val :=
        Nat.mod_eq_of_lt rr
      have iff : r=q ↔ coefficientRoute w j.val=u.val := by
        constructor
        · intro e
          have h : (atSlot f (coefficientRoute w j.val)).val=u.val := by
            have h := loc.symm.trans (congrArg Subtype.val e)
            exact congrArg (fun a : Place ds => a.2.val) h
          exact raw.symm.trans h
        · intro h
          apply Subtype.ext
          exact loc.trans (by rw [h,physical_slot])
      have unit : liveUnit live ⟨f,j⟩=CoeffErasure.residue (letter w j.val) := by
        simp [liveUnit,SeamBoundary.literalUnit,lf,hj,rs,lab,w]
      rw [hr,unit]
      simp only [Option.some.injEq,iff,hj',true_and]
  have stW : isT (letter w u.val)=true := by
    have r := physical_read f u.val
    rw [physical_slot,wr] at r
    rw [←r]
    exact decide_eq_true st
  have check := List.all_eq_true.mp (checked_ledger i s).2 u.val
    (port_mem (u.isLt.trans_eq equalWidth.symm) stW)
  have br : routedSum w u.val=CoeffErasure.wordResidue (beforeTape w u.val) :=
    of_decide_eq_true check
  change cornerWeight live q=CoeffErasure.wordResidue (beforeTape (rowWord f) u.val)
  rw [wr]
  exact eq.trans (sumEq.trans br)

#print axioms checked_ledger
#print axioms actual_corner_weight
end AK3.SSeven.FreeCap.RawChart
