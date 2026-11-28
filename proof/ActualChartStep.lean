import MarkedEdgeAdapter
import PhysicalGap

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay Seam CapSchedule
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open Curvature hiding tape

theorem duel_follows_row {ds : List Cell} (j : Place ds) (n : Nat) :
    ((duel ds)^n) (.inr j)=.inr ((faceForward ds ^ n) j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih,overlay_inner]

theorem chart_next_actual {ds : List Cell} {p : Perm (Augmented ds)}
    {es : BandList ds} {live : FaceId ds → Prop}
    (s : Live ds p es live) (j : Place ds) (lj : live j.1) (st : stable j) :
    let d := distanceAfter (rowWord j.1) j.2.val
    2≤d ∧ d≤5 ∧ (p^d) (.inr j)=.inr (chartNext j) ∧
      ∀ k, 0<k → k<d → isT (exactLabel ds ((p^k) (.inr j)))=false := by
  rcases j with ⟨f,u⟩
  let m := rawMark f
  have mark : rowMark f=some m := rawMark_spec f u st
  have row := rowMark_exact f m.1 m.2 mark
  let d := distanceAfter (rowWord f) u.val
  have interval := actual_after_interval f u m.1 m.2 row st
  change 2≤d ∧ d≤5 ∧ (p^d) (.inr ⟨f,u⟩)=.inr (chartNext ⟨f,u⟩) ∧ _ 
  refine ⟨interval.1,interval.2.1,?_,?_⟩
  · rw [live_pow s _ lj,←duel_follows_row,show (Sum.inr ⟨f,u⟩ : Augmented ds)=sideF f u by rfl,
        clock_power_exact]
    congr 1
    change (⟨f,atSlot f (u.val+d)⟩ : Place ds) =
      ⟨f,atSlot f (next m.1 m.2 u.val)⟩
    congr 1
    apply Fin.ext
    change (u.val+d)%((Blocks ds)[f.val]).length =
      (next m.1 m.2 u.val)%((Blocks ds)[f.val]).length
    have eq : next m.1 m.2 u.val = (u.val+d)%((Blocks ds)[f.val]).length := by
      change (u.val+distanceAfter (faceWord m.1 m.2) u.val)%(faceWord m.1 m.2).length = _
      rw [←row,width]
    rw [eq,Nat.mod_mod]
  · intro k hk hkd
    rw [live_pow s _ lj,←duel_follows_row]
    exact interval.2.2.2.1 k hk hkd

theorem reflected_factor (l : Letter) :
    signFactor (reflected l)=flipFactor (signFactor l) := by
  rcases l with ⟨f,b⟩
  cases b <;> rfl

theorem chart_band_factors {ds : List Cell} {p : Perm (Augmented ds)}
    {es : BandList ds} {live : FaceId ds → Prop}
    (s : Live ds p es live) (a b : Place ds) (la : live a.1) (sa : stable a)
    (mb : bandPerm es (.inr a)=.inr b) :
    live b.1 ∧ stable b ∧
      factorAt (chartRead b)=(factorAt (chartRead a)).map flipFactor := by
  obtain ⟨q,mq,lq,sg⟩ := mate_exists s a la
  rw [mb] at mq
  have eq := Sum.inr.inj mq
  subst q
  have sb : stable b := by simpa only [stable,sg,reflected] using sa
  refine ⟨lq,sb,?_⟩
  rw [(chart_data b sb).2.2.2.2,(chart_data a sa).2.2.2.2,sg,reflected_factor]
  rfl

#print axioms chart_next_actual
#print axioms chart_band_factors
end AK3.SSeven.FreeCap.RawChart
