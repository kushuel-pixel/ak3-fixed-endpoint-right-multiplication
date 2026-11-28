import ActualStableDarts

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands
open LiteralMirror LiveBoundary
open Anchored (stable rowWord)
open SeamBoundary (retained stableBand)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem stable_retained_partner (s : Live ds p es live) (a : LiveStable live) :
    bandPerm (retained ds es) (.inr a.val)=bandPerm es (.inr a.val) := by
  let x : Augmented ds := .inr a.val
  obtain ⟨⟨j,k⟩,e,alt⟩ := used_mem.mp ((s.inner a.val).mpr a.property.1)
  have sg := s.signed j (used_mem.mpr ⟨(j,k),e,.inl rfl⟩)
  rw [(partners es s.matching j k e).1] at sg
  have first : (exactLabel ds j).1=1 := by
    rcases alt with ej|ek
    · change x=j at ej
      exact ej ▸ a.property.2
    · change x=k at ek
      have f := congrArg Prod.fst sg
      exact f ▸ (ek ▸ a.property.2)
  have mem : (j,k)∈retained ds es := by simp [retained,stableBand,e,first]
  have whole := split_nd s
  change (used (retained ds es ++ SeamBoundary.erased ds es)).Nodup at whole
  rw [used_append] at whole
  have nd := (List.nodup_append.mp whole).1
  rcases alt with ej|ek
  · change x=j at ej
    change bandPerm (retained ds es) x=bandPerm es x
    rw [ej,(partners _ nd j k mem).1,(partners _ s.matching j k e).1]
  · change x=k at ek
    change bandPerm (retained ds es) x=bandPerm es x
    rw [ek,(partners _ nd j k mem).2,(partners _ s.matching j k e).2]

/-- The marked vertex step is reached on the actual stable-only boundary
by crossing the stable band and following the literal coefficient gap. -/
theorem vertex_on_actual_rim (s : Live ds p es live) (a : LiveStable live) :
    rimAt p es a.val=rimAt p es ((actualDarts s).vertex a).val := by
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
  apply Quotient.sound
  change rot.SameCycle (.inr a.val) (.inr (chartNext b.val))
  exact ⟨d,by rw [zpow_natCast]; exact endp⟩

#print axioms stable_retained_partner
#print axioms vertex_on_actual_rim
end AK3.SSeven.FreeCap.RawChart
