import KeptDegree

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape
open scoped Classical BigOperators

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem two_on_rim (s : Live ds p es live) (k : Solid p es)
    (a : ChosenDart p es live k)
    (back : chosenVertex s k (chosenVertex s k a)=a)
    (ne : chosenVertex s k a≠a) :
    let b := chosenVertex s k a
    phaseOnRim (chosenRim s k (vertexClass s k a)) live =
      (↑(turnPower (chartRead a.val.val) 0) : ZMod 5)+
      (↑(turnPower (chartRead b.val.val) 0) : ZMod 5) := by
  intro b
  let R := chosenRim s k (vertexClass s k a)
  have br : rimAt p es b.val.val=R := by
    change chosenRim s k (vertexClass s k b)=R
    rw [show vertexClass s k b=vertexClass s k a from vertex_class_step s k a]
  have neq : b.val≠a.val := fun eq=> ne (Subtype.ext eq)
  have only (q : LiveStable live) (h : rimAt p es q.val=R) : q=a.val ∨ q=b.val := by
    have tag : dartTag p es q=k := (congrArg (fTag p (retained ds es)) h).trans a.property
    let r : ChosenDart p es live k := ⟨q,tag⟩
    have hh : chosenRim s k (vertexClass s k r)=chosenRim s k (vertexClass s k a) := h
    have sr : (chosenVertex s k).SameCycle a r :=
      (Quotient.exact (chosen_rim_inj s k hh)).symm
    obtain ⟨n,_,hn⟩ := sr.exists_pow_eq'
    have two (n : Nat) : ((chosenVertex s k)^n) a=a ∨ ((chosenVertex s k)^n) a=b := by
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ',Perm.mul_apply]
        rcases ih with h|h
        · exact .inr (congrArg _ h)
        · exact .inl ((congrArg (chosenVertex s k) h).trans back)
    exact (two n).imp (fun e=>congrArg Subtype.val (hn.symm.trans e))
      (fun e=>congrArg Subtype.val (hn.symm.trans e))
  let _ := Fintype.ofFinite (LiveStable live)
  let term (d : LiveStable live) : ZMod 5 :=
    if rimAt p es d.val=R then (↑(turnPower (chartRead d.val) 0) : ZMod 5) else 0
  have eq : (∑ d ∈ ({a.val,b.val} : Finset (LiveStable live)),term d) =
      ∑ d : LiveStable live,term d := Finset.sum_subset (Finset.subset_univ _) (by
        intro x _ outside
        apply ite_eq_right
        intro h
        exact outside (by rcases only x h with eq|eq <;> simp [eq]))
  change (∑ d : LiveStable live,term d)=_
  rw [←eq,Finset.sum_insert (by simpa using neq.symm),Finset.sum_singleton]
  have ar : rimAt p es a.val.val=R := rfl
  simp only [term,ar,br,ite_true]

theorem skipped_turn_cancel (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k))
    (z : ∀ o, o≠e → phaseOnRim (chosenRim s k o) live=0)
    (a : ChosenDart p es live k) (notKeep : ¬(keepChosen s k e).keep a) :
    (turnPower (chartRead a.val.val) 0 +
      turnPower (chartRead ((chosenDarts s k).vertex a).val.val) 0)%5=0 := by
  have h : removable s k e a := not_not.mp notKeep
  have eq := two_on_rim s k a h.1 h.2.1
  rw [z _ h.2.2] at eq
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    (show (↑(turnPower (chartRead a.val.val) 0+
      turnPower (chartRead ((chosenDarts s k).vertex a).val.val) 0) : ZMod 5)=0 by
      rw [Int.cast_add]
      exact eq.symm)
  exact Int.emod_eq_zero_of_dvd dv

noncomputable def markedChosen (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k))
    (z : ∀ o, o≠e → phaseOnRim (chosenRim s k o) live=0)
    (red : NoLiteralDipole es live) :
    MarkedRelativeMap (chosenDarts s k) (keepChosen s k e) :=
  signedMarkedMap (fun d => chartRead d.val.val)
    (fun d => (chart_data _ d.val.property.2).1)
    (chosen_chart_step s k) (chosen_chart_period s k) (chosen_chart_opp_factor s k)
    (chosen_chart_reduced s red k) (skipped_turn_cancel s k e z)

#print axioms skipped_turn_cancel
#print axioms markedChosen
end AK3.SSeven.FreeCap.RawChart
