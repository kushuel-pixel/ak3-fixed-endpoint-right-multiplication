import StableFaceOrbits
import SelectedSuppression

namespace AK3.SSeven.FreeCap.RawChart
open Equiv SewnCount Scaffold Surgery BandOverlay BandDeletion Seam CapSchedule ScaffoldBands SlotPrune Switch ComponentCensus
open LiveBoundary
open SeamBoundary (retained)
open Curvature hiding tape

variable {ds : List Cell} {p : Perm (Augmented ds)}
  {es : BandList ds} {live : FaceId ds → Prop}

theorem keep_retained_used (s : Live ds p es live) (a : Augmented ds) (h : LiveKeep live a) :
    a∈used (retained ds es) := by
  rcases a with d|j
  · exact False.elim h
  · let q : LiveStable live := ⟨j,h⟩
    by_contra no
    have t := stable_retained_partner s q
    change bandPerm (retained ds es) (.inr j)=bandPerm es (.inr j) at t
    rw [unused_band _ _ no,stableMate_eq s q] at t
    exact stableMate_distinct s q (Subtype.ext (Sum.inr.inj t.symm))

noncomputable def selectedDartEquiv (s : Live ds p es live) (k : Solid p es) :
    ChosenDart p es live k ≃
      {a : Augmented ds // a∈used (retained ds es) ∧ cls p (retained ds es) a=k} :=
  Equiv.ofBijective (fun q : ChosenDart p es live k =>
      ⟨.inr q.val.val,keep_retained_used s _ q.val.property,q.property⟩) (by
    constructor
    · intro a b e
      have t : (Sum.inr a.val.val : Augmented ds)=.inr b.val.val := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext (Sum.inr.inj t))
    · rintro ⟨a,ha,tag⟩
      have hh := retained_used_keep s a ha
      cases a with
      | inl => exact False.elim hh
      | inr j =>
        exact ⟨⟨⟨j,hh⟩,tag⟩,rfl⟩)

noncomputable def selectedEdgeSideEquiv (s : Live ds p es live) (k : Solid p es) :
    CellEdges p (retained ds es) k × Bool ≃
      {a : Augmented ds // a∈used (retained ds es) ∧ cls p (retained ds es) a=k} := by
  let tr := retained ds es
  have whole := split_nd s
  change (used (tr ++ SeamBoundary.erased ds es)).Nodup at whole
  rw [used_append] at whole
  have nd := (List.nodup_append.mp whole).1
  let side (j : Fin tr.length) (b : Bool) : Augmented ds := if b then tr[j.val].2 else tr[j.val].1
  have mem (j : Fin tr.length) (b : Bool) : side j b∈used tr := by
    refine used_mem.mpr ⟨tr[j.val],List.getElem_mem j.isLt,?_⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl
  have tag (j : CellEdges p tr k) (b : Bool) : cls p tr (side j.val b)=k := by
    cases b
    · exact j.property
    · exact (edge_same p tr j.val).symm.trans j.property
  let f (x : CellEdges p tr k × Bool) :
      {a : Augmented ds // a∈used tr ∧ cls p tr a=k} :=
    ⟨side x.1.val x.2,mem x.1.val x.2,tag x.1 x.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have e : side a.val b=side c.val d := congrArg Subtype.val eq
    obtain ⟨i,j⟩ := slots_distinct nd e
    exact Prod.ext (Subtype.ext i) j
  · rintro ⟨a,ha,hk⟩
    obtain ⟨⟨x,y⟩,h,ab⟩ := used_mem.mp ha
    obtain ⟨n,lt,e⟩ := List.mem_iff_getElem.mp h
    let j : Fin tr.length := ⟨n,lt⟩
    have tagj : eTag p tr j=k := by
      change cls p tr tr[n].1=k
      rw [e]
      rcases ab with e1|e2
      · exact e1 ▸ hk
      · change a=y at e2
        exact (cls_band p tr h).trans ((congrArg (cls p tr) e2).symm.trans hk)
    rcases ab with e1|e2
    · refine ⟨(⟨j,tagj⟩,false),Subtype.ext ?_⟩
      change tr[n].1=a
      rw [e]
      exact e1.symm
    · refine ⟨(⟨j,tagj⟩,true),Subtype.ext ?_⟩
      change tr[n].2=a
      rw [e]
      exact e2.symm

theorem chosen_edge_twice (s : Live ds p es live) (k : Solid p es) :
    Nat.card (ChosenDart p es live k)=2*Nat.card (CellEdges p (retained ds es) k) := by
  rw [Nat.card_congr ((selectedDartEquiv s k).trans (selectedEdgeSideEquiv s k).symm),
    Nat.card_prod,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide,Nat.mul_comm]

theorem exact_chosen_euler (s : Live ds p es live) (k : Solid p es)
    (seed : LiveStable live) (hseed : dartTag p es seed=k)
    (z : pieceGap p (retained ds es) k=0) :
    (Nat.card (Orbits (chosenVertex s k)) : Int) -
      Nat.card (CellEdges p (retained ds es) k) +
      Nat.card (Orbits (chosenDarts s k).forward)=2 := by
  rw [chosen_vertices_count s k seed hseed,chosen_faces_count s k seed hseed]
  change 2 + (Nat.card (CellEdges p (retained ds es) k) : Int) -
    Nat.card (Fiber (vTag p (retained ds es)) k) -
    Nat.card (Fiber (fTag p (retained ds es)) k)=0 at z
  omega

#print axioms chosen_edge_twice
#print axioms exact_chosen_euler
end AK3.SSeven.FreeCap.RawChart
