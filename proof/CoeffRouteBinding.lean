import RawCoefficientLedger
import SelectedRims

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open scoped Classical BigOperators

def LedgerChecked : Prop :=
  ∀ i : Sheet, ∀ s : Bool,
    let w := faceWord i s
    (List.range w.length).all (coeffRouteCheck w)=true ∧
    (ports w).all (coeffSumCheck w)=true

theorem row_power_slot {ds : List Cell} (f : FaceId ds) (u : Slot f) (n : Nat) :
    (faceForward ds ^ n) (⟨f,u⟩ : Place ds)=⟨f,atSlot f (u.val+n)⟩ := by
  apply Sum.inr.inj (α := Surgery.Boundary ds × Bool)
  rw [←duel_follows_row,show (Sum.inr ⟨f,u⟩ : Augmented ds)=sideF f u by rfl,clock_power_exact]

theorem raw_first_corner {ds : List Cell} (cert : LedgerChecked) (live : FaceId ds → Prop)
    (f : FaceId ds) (u : Slot f) (lf : live f) (non : ¬stable ⟨f,u⟩)
    (i : Sheet) (s : Bool) (mf : rowMark f=some (i,s)) (rs : rowHasStable f) :
    ∃ q : LiveStable live,
      firstCorner live ⟨f,u⟩=some q ∧
      q.val=⟨f,atSlot f (coefficientRoute (faceWord i s) u.val)⟩ := by
  let w := faceWord i s
  have wr := rowMark_exact f i s mf
  have hb : u.val<w.length := by
    change u.val<(faceWord i s).length
    rw [←wr,width]
    exact u.isLt
  have read (n : Nat) : Anchored.read ((faceForward ds ^ n) ⟨f,u⟩) = letter w (u.val+n) := by
    rw [row_power_slot,physical_read,wr]
  have nz : isT (letter w u.val)=false := by
    have e := physical_read f u.val
    rw [physical_slot,wr] at e
    rw [←e]
    exact decide_eq_false non
  have c := List.all_eq_true.mp (cert i s).1 _ (List.mem_range.mpr hb)
  change coeffRouteCheck w u.val=true at c
  simp only [coeffRouteCheck,nz,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at c
  rcases c with ⟨⟨⟨pos,_⟩,st⟩,earlier⟩
  let d := distanceAfter w u.val
  change 0<d at pos
  have hd : stable ((faceForward ds ^ d) ⟨f,u⟩) := by
    unfold stable
    rw [read]
    exact of_decide_eq_true st
  have smaller (k : Nat) (hk : k<d) : ¬stable ((faceForward ds ^ k) ⟨f,u⟩) := by
    by_cases z : k=0
    · subst k; simpa
    · have x := List.all_eq_true.mp earlier (k-1) (List.mem_range.mpr (by change k-1<d-1; omega))
      rw [show u.val+(k-1)+1=u.val+k by omega] at x
      intro sf
      have yes : isT (letter w (u.val+k))=true := by
        rw [←read]
        exact decide_eq_true sf
      simp [yes] at x
  have equivalent : Nat.find (hit_forward (⟨f,u⟩ : Place ds) rs)=d := by
    apply Nat.le_antisymm (Nat.find_min' _ hd)
    by_contra! no
    exact smaller _ no (Nat.find_spec (hit_forward (⟨f,u⟩ : Place ds) rs))
  let q : LiveStable live := ⟨(faceForward ds ^ d) ⟨f,u⟩,power_row ⟨f,u⟩ _ ▸ lf,hd⟩
  refine ⟨q,?_,?_⟩
  · simp only [firstCorner,dite_eq_left (show live f ∧ ¬stable ⟨f,u⟩ ∧ rowHasStable f
      from ⟨lf,non,rs⟩)]
    congr 1
    apply Subtype.ext
    exact congrArg (fun k : Nat => (faceForward ds ^ k) (⟨f,u⟩ : Place ds)) equivalent
  · change (faceForward ds ^ d) (⟨f,u⟩ : Place ds)=_
    rw [row_power_slot]
    congr 1
    apply Fin.ext
    change (u.val+d)%((Blocks ds)[f.val]).length =
      (coefficientRoute w u.val)%((Blocks ds)[f.val]).length
    have e : coefficientRoute w u.val=(u.val+d)%((Blocks ds)[f.val]).length := by
      change (u.val+d)%(faceWord i s).length=_
      rw [←wr,width]
    rw [e,Nat.mod_mod]

theorem firstCorner_row {ds : List Cell} {live : FaceId ds → Prop} (j : Place ds)
    (q : LiveStable live) (e : firstCorner live j=some q) : j.1=q.val.1 := by
  by_cases h : live j.1 ∧ ¬stable j ∧ rowHasStable j.1
  · let n := Nat.find (hit_forward j h.2.2)
    have a : (⟨(faceForward ds ^ n) j,power_row j _ ▸ h.1,
          Nat.find_spec (hit_forward j h.2.2)⟩ : LiveStable live)=q := by
      exact Option.some.inj (by simpa only [firstCorner,dite_eq_left h] using e)
    exact (power_row j n).trans (congrArg (fun q : LiveStable live => q.val.1) a)
  · simp [firstCorner,h] at e

#print axioms raw_first_corner
#print axioms firstCorner_row
end AK3.SSeven.FreeCap.RawChart
