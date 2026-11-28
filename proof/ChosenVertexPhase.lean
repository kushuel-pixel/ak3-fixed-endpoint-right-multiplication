import ChosenConnected

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape
open scoped Classical BigOperators
variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

noncomputable def chosenRim (s : Live ds p es live) (k : Solid p es) :
    Orbits (chosenVertex s k) → Rim p es :=
  Quotient.lift (fun d : ChosenDart p es live k => rimAt p es d.val.val) (by
    intro a b h
    have q : (vertexPerm s).SameCycle a.val b.val := by
      apply (fiber_same (vertexPerm s) (dartTag p es) (chosen_vertex_tag s) k a b).mp
      have e : chosenVertex s k = fiberPerm (vertexPerm s) (dartTag p es) (chosen_vertex_tag s) k :=
        Equiv.ext (fun a => Subtype.ext rfl)
      rwa [←e]
    exact (vertex_same_iff_rim s a.val b.val).mp q)

theorem chosen_rim_tag (s : Live ds p es live) (k : Solid p es)
    (o : Orbits (chosenVertex s k)) : fTag p (retained ds es) (chosenRim s k o)=k := by
  induction o using Quotient.inductionOn with
  | _ a => exact a.property

theorem chosen_rim_inj (s : Live ds p es live) (k : Solid p es) :
    Function.Injective (chosenRim s k) := by
  intro a b eq
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      have h := (vertex_same_iff_rim s a.val b.val).mpr eq
      have q := (fiber_same (vertexPerm s) (dartTag p es) (chosen_vertex_tag s) k a b).mpr h
      exact q

theorem fixed_chart_nonzero (i : Sheet) (b : Bool) :
    ∀ j : Fin (relator i).length,
      (↑(turnPower (i,j.val,b) 0) : ZMod 5)≠0 := by
  fin_cases i <;> cases b <;> decide +kernel

theorem chart_phase_nonzero (c : Corner) (ok : supportedCorner c) :
    (↑(turnPower c 0) : ZMod 5)≠0 := by
  rcases c with ⟨i,j,s⟩
  exact fixed_chart_nonzero i s ⟨j,ok⟩

theorem fixed_vertex_nonzero (s : Live ds p es live) (k : Solid p es)
    (a : ChosenDart p es live k) (h : chosenVertex s k a=a) :
    phaseOnRim (chosenRim s k (vertexClass s k a)) live≠0 := by
  unfold phaseOnRim
  rw [Finset.sum_eq_single a.val]
  · change (if rimAt p es a.val.val=rimAt p es a.val.val then
        (↑(turnPower (chartRead a.val.val) 0) : ZMod 5) else 0)≠0
    simp only
    exact chart_phase_nonzero _ (chart_data _ a.val.property.2).1
  · intro b _ ne
    apply ite_eq_right
    intro eq
    have tag : dartTag p es b=k :=
      (congrArg (fTag p (retained ds es)) eq).trans a.property
    let b' : ChosenDart p es live k := ⟨b,tag⟩
    have e : chosenRim s k (vertexClass s k b')=chosenRim s k (vertexClass s k a) := eq
    have same : (chosenVertex s k).SameCycle a b' :=
      (Quotient.exact (chosen_rim_inj s k e)).symm
    obtain ⟨n,_,hn⟩ := same.exists_pow_eq'
    have fix (n : Nat) : ((chosenVertex s k)^n) a=a := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',Perm.mul_apply,ih,h]
    exact ne (congrArg Subtype.val (hn.symm.trans (fix n)))
  · simp

theorem ordinary_not_fixed (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k))
    (z : ∀ o, o≠e → phaseOnRim (chosenRim s k o) live=0)
    (a : ChosenDart p es live k) (ordinary : vertexClass s k a≠e) :
    chosenVertex s k a≠a :=
  fun fix => fixed_vertex_nonzero s k a fix (z _ ordinary)

#print axioms chosen_rim_inj
#print axioms fixed_vertex_nonzero
#print axioms ordinary_not_fixed
end AK3.SSeven.FreeCap.RawChart
