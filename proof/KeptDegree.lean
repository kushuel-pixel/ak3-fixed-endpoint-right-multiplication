import OrbitCoordinates
import ChosenVertexPhase
import CompressionFaces

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape
open scoped Classical

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem orb_full_period {D : Type} [Finite D] (v : Equiv.Perm D) (a : D) :
    ((v^rowLength v a) a)=a := by
  unfold rowLength
  rw [←Perm.cycleOf_pow_apply_self,pow_orderOf_eq_one,Perm.one_apply]

theorem ordinary_kept_degree (s : Live ds p es live) (k : Solid p es)
    (e : Orbits (chosenVertex s k))
    (zero : ∀ o, o≠e → phaseOnRim (chosenRim s k o) live=0)
    (a : KeptDart (keepChosen s k e)) (ord : vertexClass s k a.val≠e) :
    3≤orbitDegree s k (vertexClass s k a.val) := by
  let v := chosenVertex s k
  let n := rowLength v a.val
  have len : orbitDegree s k (vertexClass s k a.val)=n := orbitCoords_card v a.val
  have pos : 0<n := orbit_len_pos v a.val
  have period : (v^n) a.val=a.val := orb_full_period v a.val
  have nf : v a.val≠a.val := ordinary_not_fixed s k e zero a.val ord
  have one : n≠1 := by
    intro eq
    rw [eq,pow_one] at period
    exact nf period
  have two : n≠2 := by
    intro eq
    rw [eq,pow_two,Equiv.Perm.mul_apply] at period
    exact a.property ⟨period,nf,ord⟩
  omega

theorem exceptional_seed_phase (s : Live ds p es live) (k : Solid p es)
    (b : Rim p es) (a : ChosenDart p es live k) (ab : rimAt p es a.val.val=b)
    (nz : cornerSum live b≠0)
    (other : ∀ j : Rim p es, fTag p (retained ds es) j=k →
      j≠b → cornerSum live j=0) :
    phaseOnRim (chosenRim s k (vertexClass s k a)) live≠0 ∧
      ∀ o, o≠vertexClass s k a → phaseOnRim (chosenRim s k o) live=0 := by
  have eq : chosenRim s k (vertexClass s k a)=b := ab
  constructor
  · rw [eq,phase_on_rim_eq s]
    exact nz
  · intro o no
    rw [phase_on_rim_eq s]
    apply other _ (chosen_rim_tag s k o)
    intro h
    exact no (chosen_rim_inj s k (h.trans eq.symm))

#print axioms ordinary_kept_degree
#print axioms exceptional_seed_phase
end AK3.SSeven.FreeCap.RawChart
