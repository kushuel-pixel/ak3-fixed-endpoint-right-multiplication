import StableRimStep
import SlotOrbit

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open SeamBoundary (retained stableBand)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

def LiveKeep (live : FaceId ds → Prop) : Augmented ds → Prop
  | .inl _ => False
  | .inr q => live q.1 ∧ stable q

def keepEquiv (live : FaceId ds → Prop) : LiveStable live ≃ Subtype (LiveKeep live) where
  toFun d := ⟨.inr d.val,d.property⟩
  invFun d := match d with
    | ⟨.inr q,h⟩ => ⟨q,h⟩
    | ⟨.inl _,h⟩ => False.elim h
  left_inv _ := rfl
  right_inv d := by
    rcases d with ⟨a,ha⟩
    cases a with
    | inl => exact False.elim ha
    | inr => rfl

theorem live_vertex_first (s : Live ds p es live) (a : LiveStable live) :
    let d := distanceAfter (rowWord (stableMate s a).val.1) (stableMate s a).val.2.val
    SlotPrune.First (faces p (retained ds es)) (LiveKeep live) (.inr a.val) d ∧
    ((faces p (retained ds es))^d) (.inr a.val)=.inr ((actualDarts s).vertex a).val := by
  let b := stableMate s a
  let d := distanceAfter (rowWord b.val.1) b.val.2.val
  have steps := chart_next_actual s b.val b.property.1 b.property.2
  have lo : 2≤d := steps.1
  let rot := faces p (retained ds es)
  have hop (n : Nat) (h : n+1≤d) :
      (rot^(n+1)) (.inr a.val)=(p^(n+1)) (.inr b.val) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add,pow_one]
      change p (bandPerm (retained ds es) (.inr a.val))=p (.inr b.val)
      rw [stable_retained_partner s a,stableMate_eq s a]
    | succ n ih =>
      rw [show rot ^ (n+1+1)=rot*rot^(n+1) from pow_succ' _ _,
        show p ^ (n+1+1)=p*p^(n+1) from pow_succ' _ _,
        Perm.mul_apply,Perm.mul_apply,ih (by omega)]
      let q := (faceForward ds ^ (n+1)) b.val
      rw [live_pow s b.val b.property.1]
      change p (bandPerm (retained ds es) (.inr q))=p (.inr q)
      have e := steps.2.2.2 (n+1) (by omega) (by omega)
      rw [live_pow s b.val b.property.1] at e
      have nost : ¬stable q := by
        intro st
        have yes : isT (exactLabel ds (.inr q))=true := decide_eq_true st
        have impossible := yes.symm.trans e
        cases impossible
      rw [unused_band _ _ (coeff_not_retained s q nost)]
  have endp : (rot^d) (.inr a.val)=.inr (chartNext b.val) := by
    have h := hop (d-1) (by omega)
    rw [show d-1+1=d by omega] at h
    exact h.trans steps.2.2.1
  change SlotPrune.First rot (LiveKeep live) (.inr a.val) d ∧ _
  refine ⟨⟨by omega,?_,?_⟩,endp⟩
  · rw [endp]
    exact ((actualDarts s).vertex a).property
  · intro n pos lt pat
    have eq := hop (n-1) (by omega)
    rw [show n-1+1=n by omega,live_pow s b.val b.property.1] at eq
    rw [eq] at pat
    have yes : isT (exactLabel ds ((p^n) (.inr b.val)))=true := by
      rw [live_pow s b.val b.property.1]
      exact decide_eq_true pat.2
    have no := steps.2.2.2 n pos lt
    rw [yes] at no
    cases no

#print axioms live_vertex_first
end AK3.SSeven.FreeCap.RawChart
