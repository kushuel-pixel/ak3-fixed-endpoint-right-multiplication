import IncGraph

namespace AK3.SSeven.FreeCap.Incidence
open Equiv SewnCount BandDeletion BandOverlay CapSchedule CoeffErasure FaceRegions ComponentCensus ScaffoldBands Surgery

variable (ds : List Cell) (tr : List (BPair ds)) (all : (used tr).Perm (perimeter ds))

noncomputable def forestGraph : SimpleGraph
    (IncNodes (Components (verticesRotation ds) (StableSides ds tr))
      (GlobalRegion ds tr) (LocalBoundary ds tr)) :=
  incidenceGraph (fTag (verticesRotation ds) (StableSides ds tr)) (boundaryToRegion ds tr all)

noncomputable def site (x : Augmented ds) : IncNodes
    (Components (verticesRotation ds) (StableSides ds tr)) (GlobalRegion ds tr) (LocalBoundary ds tr) :=
  mid (Quotient.mk _ x)

theorem through_primal (x y : Augmented ds)
    (h : cls (verticesRotation ds) (StableSides ds tr) x =
      cls (verticesRotation ds) (StableSides ds tr) y) :
    (forestGraph ds tr all).Reachable (site ds tr x) (site ds tr y) := by
  have sx (d : Augmented ds) : (forestGraph ds tr all).Reachable
      (lp (cls (verticesRotation ds) (StableSides ds tr) d)) (site ds tr d) :=
    (mid_adj (fTag (verticesRotation ds) (StableSides ds tr))
      (boundaryToRegion ds tr all) (Quotient.mk _ d,false)).reachable
  exact (sx x).symm.trans (h.symm ▸ sx y)

theorem through_region (x y : Augmented ds)
    (h : cls (fullFaces ds tr) (deleted ds tr) x=cls (fullFaces ds tr) (deleted ds tr) y) :
    (forestGraph ds tr all).Reachable (site ds tr x) (site ds tr y) := by
  have sx (d : Augmented ds) : (forestGraph ds tr all).Reachable
      (rp (cls (fullFaces ds tr) (deleted ds tr) d)) (site ds tr d) :=
    (mid_adj (fTag (verticesRotation ds) (StableSides ds tr))
      (boundaryToRegion ds tr all) (Quotient.mk _ d,true)).reachable
  exact (sx x).symm.trans (h.symm ▸ sx y)

theorem all_sites_connected (x y : Augmented ds) :
    (forestGraph ds tr all).Reachable (site ds tr x) (site ds tr y) := by
  let p := verticesRotation ds
  let es := StableSides ds tr ++ deleted ds tr
  have hsame : Nat.card (Quotient (comp p es))=1 := by
    rw [←comp_perm _ (exact_partition_list ds tr),full_comp_one]
  have subs : Subsingleton (Quotient (comp p es)) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  have e : Relation.EqvGen (link p es) x y :=
    Quotient.exact (Subsingleton.elim (cls p es x) (cls p es y))
  induction e with
  | rel a b h =>
    rcases h with rfl|h
    · exact through_primal ds tr all _ _ (cls_rot _ _ _)
    · rcases List.mem_append.mp h with hl|hr
      · exact through_primal ds tr all _ _ (cls_band _ _ hl)
      · exact through_region ds tr all _ _ (cls_band _ _ hr)
  | refl => exact SimpleGraph.Reachable.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ix iy => exact ix.trans iy

theorem exact_incidence_connected : (forestGraph ds tr all).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let j : Boundary ds := ⟨0,BaseZero.outer_pos ds⟩
  refine ⟨site ds tr (port j),?_⟩
  intro k
  rcases k with (l|r)|b
  · induction l using Quotient.inductionOn with
    | _ x =>
      exact (all_sites_connected ds tr all _ x).trans
        ((mid_adj (fTag (verticesRotation ds) (StableSides ds tr))
          (boundaryToRegion ds tr all) (Quotient.mk _ x,false)).reachable.symm)
  · induction r using Quotient.inductionOn with
    | _ x =>
      exact (all_sites_connected ds tr all _ x).trans
        ((mid_adj (fTag (verticesRotation ds) (StableSides ds tr))
          (boundaryToRegion ds tr all) (Quotient.mk _ x,true)).reachable.symm)
  · induction b using Quotient.inductionOn with
    | _ x => exact all_sites_connected ds tr all _ x

theorem exact_incidence_tree {q : Perm (Boundary ds)}
    (safe : Safe (readOuter ds) (perimeter ds).formPerm q tr) : (forestGraph ds tr all).IsTree :=
  incidence_is_tree _ _ (exact_incidence_connected ds tr all) (incidence_boundary_count ds safe all)

#print axioms exact_incidence_connected
#print axioms exact_incidence_tree
end AK3.SSeven.FreeCap.Incidence
