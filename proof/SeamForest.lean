import ForestCard
import BoundaryWeight

namespace AK3.SSeven.FreeCap.SeamBoundary
open Equiv BandDeletion BandOverlay CapSchedule SewnCount ScaffoldBands ComponentCensus Incidence

section Generic
variable {D : Type} [Finite D] [DecidableEq D]
variable (p : Perm D) (a b : List (D×D)) (nd : (used (a++b)).Nodup)

abbrev L := Components p a
abbrev R := Components (faces p (a++b)) b
abbrev J := Orbits (faces p a)
abbrev U := Components p (a++b)

def gl (q : J p a) : L p a := fTag p a q

def gr (q : J p a) : R p a b :=
  Quotient.lift (cls (faces p (a++b)) b) (fun _ _ h => Quotient.sound
    (face_within _ _ ((dual_delete_face _ _ _ nd).symm ▸ h))) q

def graph : SimpleGraph (IncNodes (L p a) (R p a b) (J p a)) :=
  incidenceGraph (gl p a) (gr p a b nd)

def siteG (x : D) : IncNodes (L p a) (R p a b) (J p a) := mid (Quotient.mk _ x)

def leftFull : L p a → U p a b := Quotient.lift (cls p (a++b)) (by
  intro _ _ e
  apply closure_respects _ e
  intro x y he
  rcases he with rfl|he
  · exact cls_rot _ _ _
  · exact cls_band _ _ (List.mem_append_left _ he))

def rightFull : R p a b → U p a b := Quotient.lift (cls p (a++b)) (by
  intro _ _ e
  apply closure_respects _ e
  intro x y he
  rcases he with rfl|he
  · change cls p (a++b) x = cls p (a++b) (p (bandPerm (a++b) x))
    exact (cls_product _ _ _ (fun _ h => h) _).symm.trans (cls_rot _ _ _)
  · exact cls_band _ _ (List.mem_append_right _ he))

def siteFull : J p a → U p a b := leftFull p a b ∘ gl p a

theorem site_right (q : J p a) : siteFull p a b q=rightFull p a b (gr p a b nd q) := by
  induction q using Quotient.inductionOn with
  | _ => rfl

def fullTag : IncNodes (L p a) (R p a b) (J p a) → U p a b
  | .inl (.inl l) => leftFull p a b l
  | .inl (.inr r) => rightFull p a b r
  | .inr q => siteFull p a b q

theorem adjacent_same {x y : IncNodes (L p a) (R p a b) (J p a)}
    (h : (graph p a b nd).Adj x y) : fullTag p a b x = fullTag p a b y := by
  unfold graph incidenceGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨j,k⟩,e⟩ := h.1
  have q : fullTag p a b (sideNode (gl p a) (gr p a b nd) (j,k)) = fullTag p a b (mid j) := by
    cases k
    · rfl
    · exact (site_right p a b nd j).symm
  rcases Sym2.eq_iff.mp e with ⟨u,v⟩|⟨u,v⟩
  · rw [←u,←v]; exact q
  · rw [←u,←v]; exact q.symm

theorem tag_on_reach {x y : IncNodes (L p a) (R p a b) (J p a)}
    (h : (graph p a b nd).Reachable x y) :
    fullTag p a b x=fullTag p a b y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons e w ih => exact (adjacent_same p a b nd e).trans ih

theorem sites_reach (x y : D) (eq : cls p (a++b) x=cls p (a++b) y) :
    (graph p a b nd).Reachable (siteG p a b x) (siteG p a b y) := by
  have sx (u : D) : (graph p a b nd).Reachable (lp (cls p a u)) (siteG p a b u) :=
    (mid_adj (gl p a) (gr p a b nd) (Quotient.mk _ u,false)).reachable
  have rx (u : D) : (graph p a b nd).Reachable (rp (cls (faces p (a++b)) b u)) (siteG p a b u) :=
    (mid_adj (gl p a) (gr p a b nd) (Quotient.mk _ u,true)).reachable
  have e : Relation.EqvGen (link p (a++b)) x y := Quotient.exact eq
  clear eq
  induction e with
  | rel u v h =>
    rcases h with rfl|h
    · exact (sx u).symm.trans ((cls_rot _ _ _).symm ▸ sx (p u))
    · rcases List.mem_append.mp h with h|h
      · exact (sx u).symm.trans ((cls_band _ _ h).symm ▸ sx v)
      · exact (rx u).symm.trans ((cls_band _ _ h).symm ▸ rx v)
  | refl => exact SimpleGraph.Reachable.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem rep_at_site (t : IncNodes (L p a) (R p a b) (J p a)) :
    ∃ x : D, (graph p a b nd).Reachable t (siteG p a b x) := by
  rcases t with (l|r)|j
  · induction l using Quotient.inductionOn with
    | _ x => exact ⟨x,(mid_adj (gl p a) (gr p a b nd) (Quotient.mk _ x,false)).reachable⟩
  · induction r using Quotient.inductionOn with
    | _ x => exact ⟨x,(mid_adj (gl p a) (gr p a b nd) (Quotient.mk _ x,true)).reachable⟩
  · induction j using Quotient.inductionOn with
    | _ x => exact ⟨x,SimpleGraph.Reachable.rfl⟩

noncomputable def compEquiv : (graph p a b nd).ConnectedComponent ≃ U p a b :=
  Equiv.ofBijective (Quot.lift (fullTag p a b) (fun _ _ => tag_on_reach p a b nd)) (by
    constructor
    · intro x y e
      induction x using Quot.inductionOn with
      | _ u =>
        induction y using Quot.inductionOn with
        | _ v =>
          apply Quot.sound
          change fullTag p a b u=fullTag p a b v at e
          obtain ⟨i,hi⟩ := rep_at_site p a b nd u
          obtain ⟨j,hj⟩ := rep_at_site p a b nd v
          have same := (tag_on_reach p a b nd hi).symm.trans (e.trans (tag_on_reach p a b nd hj))
          exact hi.trans ((sites_reach p a b nd i j same).trans hj.symm)
    · intro u
      induction u using Quotient.inductionOn with
      | _ x => exact ⟨(graph p a b nd).connectedComponentMk (siteG p a b x),rfl⟩)

theorem partition_forest (z : gap p (a++b)=0) : (graph p a b nd).IsAcyclic := by
  apply acyclic_of_card
  rw [Nat.card_congr (compEquiv p a b nd),Nat.card_sum,Nat.card_sum]
  change Nat.card (incidenceGraph (gl p a) (gr p a b nd)).edgeSet + _ = _
  rw [half_card]
  have := partition_boundary_count p a b nd z
  change Nat.card (J p a) + Nat.card (U p a b) = Nat.card (L p a) + Nat.card (R p a b) at this
  omega

end Generic
#print axioms compEquiv
#print axioms partition_forest
end AK3.SSeven.FreeCap.SeamBoundary
