import LiveCornerTotal
import SelectedMap

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiteralMirror LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape
open scoped Classical BigOperators

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

noncomputable def phaseOnRim (b : Rim p es) (live : FaceId ds → Prop) : ZMod 5 :=
  letI := Fintype.ofFinite (LiveStable live)
  ∑ q : LiveStable live, if rimAt p es q.val=b then
    (↑(turnPower (chartRead q.val) 0) : ZMod 5) else 0

theorem phase_on_rim_eq (_s : Live ds p es live) (b : Rim p es) :
    phaseOnRim b live=cornerSum live b := by
  unfold phaseOnRim cornerSum
  apply Finset.sum_congr rfl
  intro q _
  rw [(chart_data q.val q.property.2).2.2.2.1,actual_corner_weight q]

theorem selected_phase_unique (s : Live ds p es live)
    (k : Solid p es) (b : Rim p es) (hb : fTag p (retained ds es) b=k)
    (nz : cornerSum live b≠0)
    (others : ∀ j : Rim p es, fTag p (retained ds es) j=k →
      j≠b → cornerSum live j=0)
    (seed : LiveStable live) (hseed : fTag p (retained ds es) (rimAt p es seed.val)=k) :
    let e := selectedVertexRimEquiv s k seed hseed
    ∃ ex, phaseOnRim (e ex).val live≠0 ∧
      (∀ j, j≠ex → phaseOnRim (e j).val live=0) := by
  intro e
  let ex := e.symm ⟨b,hb⟩
  have exb : (e ex).val=b := congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩)
  refine ⟨ex,?_,?_⟩
  · rw [exb,phase_on_rim_eq s b]
    exact nz
  · intro j h
    rw [phase_on_rim_eq s]
    apply others _ (e j).property
    intro jbe
    apply h
    apply e.injective
    exact Subtype.ext (jbe.trans exb.symm)

#print axioms phase_on_rim_eq
#print axioms selected_phase_unique
end AK3.SSeven.FreeCap.RawChart
